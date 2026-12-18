"""The report of a run of check.py: check/_work/report.md (GitHub Flavored Markdown, laid out as a CODECHECK
certificate), its figures in check/_work/report/, and check/_work/junit.xml (the JUnit XML read by Jenkins, GitLab
and GitHub: one testsuite per folder of the check, one testcase per step).

Nothing scientific is written here. Every sentence of the report is read from an existing source:
- the statements, their full status, their named hypotheses and their first sentence: the paper as deposited
  (paper/source_en.zip), matched to the tables "Statement by statement" of the pages of the sections
  (check/<section>/README.md, proof/Proof/1_Framework/README.md), which give their Lean names and their steps;
- the named hypotheses: proof/HYPOTHESES.md;
- the numbers of the paper: _tools/results/results.md;
- the steps: _tools/steps/*.json.
A status is given to a step, never to a folder: a number is "passed" only when a step of this run that runs its
source reads it back in its expected values, and the step passed.

check.py calls write_report(results, conditions, work) at the end of a run. The report can be written again from
a saved run, with the standard library only:

    python _tools/report.py [WORK]       reads WORK/summary.json, WORK/run.json and WORK/logs/ (default: check/_work)
"""
import hashlib
import json
import os
import re
import statistics
import sys
import xml.etree.ElementTree as ET
import zipfile
from functools import lru_cache
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
CHECK = TOOLS.parent
REPO = CHECK.parent
FOLDERS = ('proof', '1_Framework', '2_Emergence', '3_Enumerating_the_zeros', '4_Entry_before_P', '5_The_P_cycle',
           '6_The_C_cycle', '7_The_E_cycle', '7z_The_engine', '8_AF', '9_Conclusion')
STATEMENT_PAGES = [('1_Framework', REPO / 'proof' / 'Proof' / '1_Framework' / 'README.md')] + [
    (f, CHECK / f / 'README.md') for f in FOLDERS if f not in ('proof', '1_Framework')]
PAPER_ZIP = REPO / 'paper' / 'source_en.zip'
HYPOTHESES = REPO / 'proof' / 'HYPOTHESES.md'
PAPER_TITLE = 'Presence, Convergence, Emergence: the Riemann hypothesis practised by Risen Learning'
PAPER_DOI = '10.5281/zenodo.24686158'
NAMED_LEVELS = ('short', 'medium', 'long')
X_OF = re.compile(r'\bX = ([0-9^,]+)')     # the X of the article that a step states in its description
LOG_TAIL = 20
FALLBACK_TEMPLATE = """# {{title}}

> **{{verdict}}**

## 1. Summary

{{summary_table}}

![Steps by result]({{fig_map}})

## 2. Paper and deposit

{{paper_and_deposit}}

## 3. Environment and commands

{{environment_table}}

{{commands}}

## 4. The demonstration, folder by folder

{{folders}}

## 5. The chain

{{chain}}

## 6. Statistics

{{statistics}}

![Deviations against tolerances]({{fig_deviations}})

![Time by folder]({{fig_time}})

## 7. Discrepancies, not run, fingerprints

### Discrepancies

{{discrepancies}}

### Not run

{{not_run}}

### Fingerprints

{{fingerprints}}
"""


# ---------------------------------------------------------------- sources

def sha256(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load_steps():
    """Every declared step, with the folder of the check it belongs to."""
    steps = {}
    for f in sorted((TOOLS / 'steps').glob('*.json')):
        for s in json.loads(f.read_text(encoding='utf-8'))['steps']:
            parts = Path(s['cwd']).parts
            if len(parts) > 1 and parts[0] == 'check' and parts[1] in FOLDERS:
                folder = parts[1]
            elif f.stem in FOLDERS:
                folder = f.stem
            else:
                folder = 'proof'
            steps[s['id']] = dict(s, folder=folder)
    return steps


def step_files(steps):
    """{file: [step ids]}: the files a step runs or writes (its arguments and its "produces")."""
    files = {}
    for s in steps.values():
        base = REPO / s['cwd']
        for a in [*s['run'][1:], *s.get('produces', [])]:
            a = str(a)
            if a.startswith('-') or '.' not in a:
                continue
            files.setdefault((base / a).resolve(), []).append(s['id'])
    return files


def relink(text, base, work):
    """Markdown links of a source written in `base`, rewritten for a report written in `work` (which holds a copy
    of check/): a link into check/ points to the copy, a link outside check/ to the deposit."""
    def fix(m):
        target = m.group(2)
        if re.match(r'^[a-z]+:|^#', target):
            return m.group(0)
        path, _, anchor = target.partition('#')
        dest = (base / path).resolve()
        try:
            dest = work / dest.relative_to(CHECK)
        except ValueError:
            pass
        rel = os.path.relpath(dest, work).replace(os.sep, '/')
        return f'[{m.group(1)}]({rel}{"#" + anchor if anchor else ""})'
    return re.sub(r'\[([^\]]*)\]\(([^)\s]+)\)', fix, text)


def table_rows(lines, start):
    """The rows of the Markdown table that begins at or after `start`, as lists of cells (header excluded)."""
    i = start
    while i < len(lines) and not lines[i].startswith('|'):
        i += 1
    rows = []
    for line in lines[i + 2:]:
        if not line.startswith('|'):
            break
        rows.append([c.strip() for c in split_row(line)])
    return lines[i] if i < len(lines) else '', rows


def split_row(line):
    """Cells of a table row; a | inside backquotes or escaped is not a separator."""
    cells, cur, code = [], '', False
    s = line.strip()[1:-1] if line.strip().endswith('|') else line.strip()[1:]
    k = 0
    while k < len(s):
        ch = s[k]
        if ch == '\\' and k + 1 < len(s) and s[k + 1] == '|':
            cur += '\\|'
            k += 2
            continue
        if ch == '`':
            code = not code
        if ch == '|' and not code:
            cells.append(cur)
            cur = ''
        else:
            cur += ch
        k += 1
    cells.append(cur)
    return cells


def read_results_md():
    """The rows of results.md: main numbers (section 2) and number by number (section 6)."""
    p = TOOLS / 'results' / 'results.md'
    if not p.exists():
        return [], []
    lines = p.read_text(encoding='utf-8').splitlines()
    def section(title):
        for i, l in enumerate(lines):
            if l.startswith('## ') and title in l:
                return table_rows(lines, i)[1]
        return []
    return section('Main numbers'), section('Number by number')


def link_targets(cell):
    """The files named by the links of a Source cell of results.md."""
    return [(TOOLS / 'results' / t.partition('#')[0]).resolve() for t in re.findall(r'\]\(([^)]+)\)', cell)]


def source_folder(cell):
    """The folder of the check named by the first link of a Source cell of results.md."""
    for dest in link_targets(cell):
        try:
            parts = dest.relative_to(CHECK).parts
        except ValueError:
            continue
        if parts and parts[0] in FOLDERS:
            return parts[0], dest
    return None, None


def read_statements():
    """The tables "Statement by statement" of the pages of the sections: [(heading, folder, rows, base)], rows as
    (id, statement, status, lean, replay)."""
    out = []
    for folder, p in STATEMENT_PAGES:
        if p.exists():
            out += [(h, folder, rows, base) for h, rows, base in statements_of(p)]
    return out


def statements_of(p):
    lines = p.read_text(encoding='utf-8').splitlines()
    try:
        start = next(i for i, l in enumerate(lines) if l.startswith('## ') and 'Statement by statement' in l)
    except StopIteration:
        return []
    out, heading, i = [], None, start + 1
    while i < len(lines):
        l = lines[i]
        if l.startswith('## '):
            break
        if l.startswith('### '):
            heading = l[4:].strip()
        if l.startswith('| <a id='):
            j = i
            while not lines[j - 1].startswith('| Id'):
                j -= 1
            _, rows = table_rows(lines, j - 1)
            parsed = [(re.sub(r'<a id="[^"]*"></a>', '', r[0]).strip(), r[1], r[2], r[3], r[4]) for r in rows if len(r) >= 5]
            out.append((heading, parsed, p.parent))
            while i < len(lines) and lines[i].startswith('|'):
                i += 1
            continue
        i += 1
    return out


@lru_cache(maxsize=1)
def hypothesis_names():
    """The named hypotheses of the proof (first column of proof/HYPOTHESES.md)."""
    if not HYPOTHESES.exists():
        return frozenset()
    names = set()
    for l in HYPOTHESES.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^\| `([^`\s]+)', l)
        if m:
            names.add(m.group(1))
    return frozenset(names)


# ---------------------------------------------------------------- the paper as deposited

BRACE = r'\{((?:[^{}]|\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})*)\}'
SUP = dict(zip('0123456789+-−=()nikx', '⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁻⁼⁽⁾ⁿⁱᵏˣ'))
SUB = dict(zip('0123456789+-=()aeoxhklmnpstij', '₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼ'))
SYMBOLS = {
    'alpha': 'α', 'beta': 'β', 'gamma': 'γ', 'delta': 'δ', 'epsilon': 'ε', 'varepsilon': 'ε', 'zeta': 'ζ', 'eta': 'η',
    'theta': 'θ', 'vartheta': 'ϑ', 'kappa': 'κ', 'lambda': 'λ', 'mu': 'μ', 'nu': 'ν', 'xi': 'ξ', 'pi': 'π', 'rho': 'ρ',
    'sigma': 'σ', 'tau': 'τ', 'phi': 'φ', 'varphi': 'φ', 'chi': 'χ', 'psi': 'ψ', 'omega': 'ω', 'Gamma': 'Γ',
    'Delta': 'Δ', 'Theta': 'Θ', 'Lambda': 'Λ', 'Xi': 'Ξ', 'Pi': 'Π', 'Sigma': 'Σ', 'Phi': 'Φ', 'Psi': 'Ψ',
    'Omega': 'Ω', 'le': '≤', 'leq': '≤', 'ge': '≥', 'geq': '≥', 'ne': '≠', 'neq': '≠', 'to': '→', 'mapsto': '↦',
    'infty': '∞', 'cdot': '·', 'times': '×', 'in': '∈', 'notin': '∉', 'sum': '∑', 'prod': '∏', 'int': '∫',
    'pm': '±', 'approx': '≈', 'sim': '∼', 'subset': '⊂', 'subseteq': '⊆', 'cup': '∪', 'cap': '∩', 'forall': '∀',
    'exists': '∃', 'partial': '∂', 'ell': 'ℓ', 'dots': '…', 'ldots': '…', 'cdots': '⋯', 'mid': '|', 'langle': '⟨',
    'rangle': '⟩', 'lfloor': '⌊', 'rfloor': '⌋', 'lceil': '⌈', 'rceil': '⌉', 'prime': '′', 'circ': '∘',
    'equiv': '≡', 'iff': '⇔', 'Rightarrow': '⇒', 'rightarrow': '→', 'leftarrow': '←', 'setminus': '∖',
    'emptyset': '∅', 'varnothing': '∅', 'otimes': '⊗', 'oplus': '⊕', 'wedge': '∧', 'vee': '∨', 'neg': '¬',
    'lvert': '|', 'rvert': '|', 'Vert': '‖', 'lVert': '‖', 'rVert': '‖', 'quad': ' ', 'qquad': ' '}
BLACKBOARD = {'R': 'ℝ', 'C': 'ℂ', 'Z': 'ℤ', 'Q': 'ℚ', 'N': 'ℕ', 'F': '𝔽', 'P': 'ℙ'}
FRACTIONS = {'12': '½', '14': '¼', '34': '¾', '13': '⅓', '23': '⅔'}
SYMBOLS.update({'varpi': 'ϖ', 'top': 'ᵀ', 'succeq': '⪰', 'preceq': '⪯', 'succ': '≻', 'prec': '≺', 'lesssim': '≲',
                'gtrsim': '≳', 'll': '≪', 'gg': '≫', 'perp': '⊥', 'hbar': 'ℏ', 'Re': 'Re', 'Im': 'Im'})
SUP.update({'ᵀ': 'ᵀ', '′': '′', '*': '*'})
SUB.update({'ρ': 'ᵨ', 'β': 'ᵦ', 'γ': 'ᵧ', 'φ': 'ᵩ', 'χ': 'ᵪ', 'r': 'ᵣ', 'u': 'ᵤ', 'v': 'ᵥ'})


def _script(x, table, mark):
    x = x.strip()
    if x and all(c in table for c in x):
        return ''.join(table[c] for c in x)
    return mark + (x if len(x) == 1 else '(' + x + ')')


def delatex(s):
    """The LaTeX of the deposited source, as plain Unicode text with Markdown emphasis and code."""
    s = s.replace('\\allowbreak{}', '').replace('\\_', '_').replace('\\%', '%').replace('\\&', '&').replace('\\#', '#')
    s = s.replace('\\{', '\x01').replace('\\}', '\x02').replace('\\ ', ' ').replace('\\|', '‖')
    s = re.sub(r'\\tfrac\{?(\d)\}?\{?(\d)\}?', lambda m: FRACTIONS.get(m.group(1) + m.group(2), m.group(1) + '/' + m.group(2)), s)
    s = re.sub(r'\\(?:rm|it|bf)\b\s*', '', s)
    s = re.sub(r'\\sqrt\s*([0-9A-Za-z])(?![0-9A-Za-z])', r'√\1', s)
    s = re.sub(r'\\mathbb\s*\{?([A-Z])\}?', lambda m: BLACKBOARD.get(m.group(1), m.group(1)), s)
    s = re.sub(r'\\([A-Za-z]+)', lambda m: SYMBOLS.get(m.group(1), m.group(0)), s)
    s = re.sub(r'\s+(?=[_^]\{)', '', s)
    s = re.sub(r'\\needspace\{[^{}]*\}|\\label\{[^{}]*\}|\\protect|\\nobreak', '', s)
    s = re.sub(r'\\tfrac12\b|\\tfrac\{1\}\{2\}|\\frac\{1\}\{2\}', '½', s)
    for _ in range(6):
        t = re.sub(r'\\t?frac\{([^{}]*)\}\{([^{}]*)\}', r'\1/\2', s)
        t = re.sub(r'\\hyperref\[[^\]]*\]\{([^{}]*)\}', r'\1', t)
        t = re.sub(r'\\href\{[^{}]*\}\{([^{}]*)\}', r'\1', t)
        t = re.sub(r'\\texttt\{([^{}]*)\}', lambda m: '`' + m.group(1).replace('`', '') + '`', t)
        t = re.sub(r'\\(?:emph|textit)\{([^{}]*)\}', r'*\1*', t)
        t = re.sub(r'\\textbf\{([^{}]*)\}', r'**\1**', t)
        t = re.sub(r'\\textsuperscript\{([^{}]*)\}', lambda m: _script(m.group(1), SUP, '^'), t)
        t = re.sub(r'\\textsubscript\{([^{}]*)\}', lambda m: _script(m.group(1), SUB, '_'), t)
        t = re.sub(r'\\mathbb\{?([A-Z])\}?', lambda m: BLACKBOARD.get(m.group(1), m.group(1)), t)
        t = re.sub(r'\\sqrt\{([^{}]*)\}', lambda m: '√' + (m.group(1) if len(m.group(1)) == 1 else '(' + m.group(1) + ')'), t)
        t = re.sub(r'\\(?:mathrm|mathbf|mathit|mathcal|operatorname|text|textrm|hat|tilde|bar|overline|widehat|widetilde)\{([^{}]*)\}', r'\1', t)
        t = re.sub(r'\^\{([^{}]*)\}', lambda m: _script(m.group(1), SUP, '^'), t)
        t = re.sub(r'_\{([^{}]*)\}', lambda m: _script(m.group(1), SUB, '_'), t)
        if t == s:
            break
        s = t
    s = re.sub(r'\\[()\[\]]', '', s)
    s = re.sub(r'\\(?:left|right|displaystyle|,|;|!|:)', ' ', s)
    s = re.sub(r'\\([A-Za-z]+)', lambda m: SYMBOLS.get(m.group(1), m.group(1)), s)
    s = re.sub(r'(?<=[A-Za-zα-ωΑ-Ω])\^([0-9*′])', lambda m: SUP.get(m.group(1), '^' + m.group(1)), s)
    s = s.replace('~', ' ').replace('{', '').replace('}', '').replace('$', '').replace('\x01', '{').replace('\x02', '}')
    return ' '.join(s.split())


@lru_cache(maxsize=1)
def paper():
    """The statements of the deposited paper: (sections, statements, text), statements as (position, title, bracket, body)."""
    if not PAPER_ZIP.exists():
        return [], [], ''
    with zipfile.ZipFile(PAPER_ZIP) as z:
        t = z.read('main.tex').decode('utf-8').replace('\r\n', '\n')
    secs = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(r'\\((?:sub)*)section\*?' + BRACE, t)]
    stm = []
    def head(h):
        m = re.match(r'^(.*?)\s*\[(.*)\]\s*\.?\s*$', h.strip(), re.S)
        return (m.group(1), m.group(2)) if m else (h.strip().rstrip('.'), None)
    for m in re.finditer(r'\\begin\{enonce\}' + BRACE + r'(.*?)\\end\{enonce\}', t, re.S):
        stm.append((m.start(), *head(m.group(1)), m.group(2)))
    for m in re.finditer(r'\\needspace\{4\\baselineskip\}\\textbf' + BRACE, t):
        end = t.find('\n\n', m.end())
        stm.append((m.start(), *head(m.group(1)), t[m.end():end if end > 0 else None]))
    stm.sort()
    return secs, stm, t


def _key(s):
    s = re.sub(r'^\d+(\.\d+)*\s+', '', s)
    s = re.sub(r'\\allowbreak\{\}|\\(?:texttt|emph|textbf|textit|texorpdfstring)\b', '', s)
    s = re.sub(r'\*\(.*?\)\*', '', s.replace('\\', ''))
    return re.sub(r'[^0-9a-zα-ωλ♡❤]', '', s.lower())


def _scope(sid):
    secs, _, t = paper()
    def rng(pred, level):
        for i, (p, lv, ti) in enumerate(secs):
            if lv == level and pred(ti.replace('\\texorpdfstring{', '')):
                return p, next((q for q, l2, _ in secs[i + 1:] if len(l2) <= len(level)), len(t))
        return 0, len(t)
    parts = sid.split('.')
    if parts[0].isdigit() and len(parts) >= 3:
        return rng(lambda ti: ti.startswith(f'{parts[0]}.{parts[1]} '), 'sub')
    if parts[0].isdigit():
        return rng(lambda ti: ti.startswith(f'{parts[0]}. '), '')
    if parts[0] == 'C':
        return rng(lambda ti: ti.startswith('Conclusion'), '')
    if parts[0] == 'E':
        return rng(lambda ti: ti == 'The engine', '')
    return 0, len(t)


def paper_statement(sid, title):
    """The statement of the paper with this id and title: (title, bracket, body), or None."""
    _, stm, _ = paper()
    if not stm:
        return None
    a, b = _scope(sid)
    k = _key(re.sub(r'^' + re.escape(sid) + r'\s+', '', title))
    cands = [s for s in stm if a <= s[0] < b]
    hit = [s for s in cands if _key(s[1]) == k] or [s for s in cands if k and (_key(s[1]).startswith(k) or k.startswith(_key(s[1])))]
    return hit[0][1:] if len(hit) == 1 else None


def first_sentence(body, limit=600, least=0):
    """The first sentence of a text of the paper (and the next ones, while shorter than `least` characters)."""
    s = delatex(body)
    s = re.sub(r'^\*Statement\.\*\s*', '', s)
    end = 0
    for m in re.finditer(r'(?<=[a-z0-9)\]’”*`′])\.(?=\s+[A-Z(“*]|\s*$)', s):
        end = m.end()
        if end >= least:
            break
    s = s[:end] if end else s
    return s if len(s) <= limit else s[:limit].rsplit(' ', 1)[0] + ' …'


def section_sentence(folder):
    """The first sentence of the section of the paper that the folder follows."""
    secs, _, t = paper()
    pred = {'7z_The_engine': lambda ti: ti == 'The engine', '9_Conclusion': lambda ti: ti.startswith('Conclusion')}.get(
        folder, lambda ti: ti.startswith(folder.split('_')[0] + '. '))
    for i, (p, lv, ti) in enumerate(secs):
        if lv == '' and pred(ti):
            nxt = secs[i + 1][0] if i + 1 < len(secs) else len(t)
            for para in t[p:nxt].split('\n\n')[1:]:
                para = para.strip()
                if para and not para.startswith('\\'):
                    return first_sentence(para, 500, 200)
            break
    return ''


def statement_info(sid, title, status, lean, base, work):
    """Title, full status, named hypotheses, Lean names (linked) and first sentence of a statement of the paper."""
    hyp_names = hypothesis_names()
    found = paper_statement(sid, title)
    t = re.sub(r'^' + re.escape(sid) + r'\s+', '', title)
    t = re.sub(r'\s*\*\(.*?\)\*\s*$', '', t)
    info = {'title': t, 'status': status, 'hyps': [], 'sentence': '', 'in_paper': found is not None}
    if found:
        ptitle, bracket, body = found
        info['title'] = re.sub(r'^' + re.escape(sid) + r'\s+', '', delatex(ptitle))
        info['sentence'] = first_sentence(body)
        if bracket:
            before = re.split(r';?\s*Lean:', bracket, maxsplit=1)[0]
            info['status'] = delatex(before).rstrip(' ;')
            for under in re.findall(r'under (.*?)(?:;|$)', before):
                info['hyps'] += [delatex('\\texttt{' + n + '}').strip('`') for n in re.findall(r'\\texttt' + BRACE, under)]
    pairs = re.findall(r'`([^`]+)`(?:\s*\(\[[^\]]*\]\(([^)]+)\)\))?', lean)
    names = [(n, l) for n, l in pairs if '/' not in n]
    info['cone_hyps'] = [n for n, _ in names if n.split()[0] in hyp_names and n not in info['hyps']]
    seen, hyps = set(), []
    for h in info['hyps']:
        if h not in seen:
            seen.add(h)
            hyps.append(h)
    info['hyps'] = hyps
    thms = [(n, l) for n, l in names if n.split()[0] not in hyp_names]
    full = {n for n, _ in thms}
    thms = [(n, l) for n, l in thms if not any(o != n and o.endswith('.' + n) for o in full)]
    uniq = []
    for n, l in thms:
        if n not in [u for u, _ in uniq]:
            uniq.append((n, l))
    info['lean'] = [relink(f'[`{n}`]({l})', base, work) if l else f'`{n}`' for n, l in uniq[:3]]
    info['lean_more'] = max(0, len(uniq) - 3)
    return info


def diagram_line(heading):
    """The line "On the diagram: …" of the part of the paper with this heading: the edges the part follows."""
    secs, _, t = paper()
    number = (heading or '').split(' ')[0]
    for i, (p, lv, ti) in enumerate(secs):
        if lv in ('', 'sub') and ti.replace('\\texorpdfstring{', '').startswith(number + ' '):
            nxt = secs[i + 1][0] if i + 1 < len(secs) else len(t)
            m = re.search(r'\\emph\{(On the diagram:(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}', t[p:nxt])
            return delatex(m.group(1)) if m else ''
    return ''


# ---------------------------------------------------------------- data of the run

def result_of(r):
    return 'passed' if r.get('ok') is True else 'failed' if r.get('ok') is False else 'not run'


def log_tail(work, sid, n=LOG_TAIL):
    p = work / 'logs' / f'{sid}.txt'
    if not p.exists():
        return ''
    return '\n'.join(p.read_text(encoding='utf-8', errors='replace').splitlines()[-n:])


def deviation(v):
    """|replayed - expected|, the tolerance and the relative deviation, for a value judged by "close"."""
    c = v.get('check', {})
    if 'close' not in c:
        return None
    try:
        got = float(re.sub(r'^\[?\s*([-+0-9.eE]+).*$', r'\1', str(v['value'])))
        target, tol = float(c['close'][0]), float(c['close'][1])
    except (ValueError, TypeError, IndexError):
        return None
    return abs(got - target), tol, (abs(got - target) / abs(target) if target else None)


def check_text(c):
    if 'equal' in c:
        return f"= {c['equal']}"
    if 'close' in c:
        return f"{c['close'][0]} ± {c['close'][1]}"
    if 'round_up' in c:
        return f"≤ {c['round_up']} (rounding up)"
    if 'prefix' in c:
        return f"begins with {c['prefix']}"
    if 'positive' in c:
        return '> 0'
    return json.dumps(c, ensure_ascii=False)


def cell(s, limit=None):
    s = ' '.join(str(s).split()).replace('|', '\\|')
    return s if not limit or len(s) <= limit else s[:limit - 1] + '…'


def digits(s, n=17):
    """Long decimals cut to n significant digits; the whole value stays in summary.json."""
    def cut(m):
        sig = re.sub(r'^[-−+]?0*\.?0*', '', m.group(0)).replace('.', '')
        if len(sig) <= n:
            return m.group(0)
        keep, k = '', 0
        for ch in m.group(0):
            keep += ch
            if ch.isdigit() and (k or ch != '0'):
                k += 1
            if k >= n:
                break
        return keep + '…'
    return re.sub(r'[-−+]?\d+\.\d+', cut, str(s))


def fmt_s(x):
    return f'{x:.1f}'


def plural(n, word):
    return f'{n} {word}' + ('' if n == 1 else 's')


NUM = re.compile(r'\d{1,3}(?:,\d{3})+(?:\.\d+)?|\d+\.\d+(?:[eE][-+]?\d+)?|\d{4,}')


def literals(text):
    out = []
    for m in NUM.findall(str(text)):
        try:
            out.append(float(m.replace(',', '')))
        except ValueError:
            pass
    return out


def reads(step, text):
    """True when one of the expected values of the step (its labels and checks) is a number of `text`."""
    mine = [x for e in step.get('expected', []) for x in literals(e.get('label', '')) + literals(json.dumps(e.get('check', {})))]
    return any(abs(a - b) <= 1e-6 * max(abs(a), abs(b), 1e-300) for a in literals(text) for b in mine)


def ids(xs, k=3):
    xs = list(xs)
    return ', '.join(f'`{x}`' for x in xs[:k]) + (f' +{len(xs) - k}' if len(xs) > k else '')


def folder_title(folder):
    """The title of the folder's page, numbered like the section of the paper it follows."""
    p = CHECK / folder / 'README.md'
    title = {'proof': 'The Lean proof (proof/)', '1_Framework': '1. Framework (Lean)'}.get(folder, folder)
    if p.exists():
        title = next((l[2:].strip() for l in p.read_text(encoding='utf-8').splitlines() if l.startswith('# ')), title)
    number = folder.split('_')[0]
    if folder != 'proof' and not title.startswith(number + '.'):
        title = f'{number}. {title}'
    return title


def check_rules():
    """in_level() of check.py: the rule that chooses the steps of a level, read where it is written."""
    import importlib.util
    spec = importlib.util.spec_from_file_location('check_rules', CHECK / 'check.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def x_of(step):
    """The X of the article a step states (its description), the same at every level; '—' for a step without one."""
    if 'X' in step:
        return str(step['X'])
    m = X_OF.search(step.get('what', ''))
    return m.group(1).rstrip(',') if m else '—'


# ---------------------------------------------------------------- the report

def write_report(results, conditions, work):
    """Writes work/report.md, work/report/*.svg and work/junit.xml; returns the paths written."""
    work = Path(work)
    steps = load_steps()
    files = step_files(steps)
    by_id = {r['id']: r for r in results}
    main_rows, number_rows = read_results_md()
    statements = read_statements()

    args = conditions.get('arguments', [])
    lv = conditions.get('level') or {}
    level = lv.get('name') or 'all steps'
    keys = lv.get('settings')
    level_ids = set(lv['steps']) if lv.get('steps') is not None else set(steps)
    selected = any(a in ('--step', '--group', '--fast') for a in args)
    scope_word = 'in this run' if selected else 'at this level'
    no_sdk = bool(conditions.get('no_sdk'))
    rules = check_rules()
    named = {n: json.loads((CHECK / 'levels' / f'{n}.json').read_text(encoding='utf-8')) for n in NAMED_LEVELS
             if (CHECK / 'levels' / f'{n}.json').exists()}

    def level_of(sid):
        return next((n for n, k in named.items() if rules.in_level(steps[sid], k)), 'long')

    def sized(c):
        """' (reduced instance: isolation_height 50)' for a step of this run at a size other than the article's."""
        r = by_id.get(c, {})
        if r.get('instance') not in ('reduced', 'beyond'):
            return ''
        size = ', '.join(f'{k} {v}' for k, v in r.get('size', {}).items())
        return f"; {'reduced instance' if r['instance'] == 'reduced' else 'beyond the published instances'}: {size}"

    def by_steps(cands, text=None):
        """(state, cell) of a number or a statement from the steps that can replay it. With `text`, a step of the
        run counts only if it reads the number back among its expected values."""
        cands = [c for c in cands if c in steps]
        ran = [c for c in cands if c in by_id]
        # a number of the paper is never attested by a reduced instance: it is compared with its own published value
        reading = [c for c in ran if text is None or (reads(steps[c], text) and not sized(c))]
        if reading:
            res = [result_of(by_id[c]) for c in reading]
            state = 'failed' if 'failed' in res else 'passed' if 'passed' in res else 'not run'
            return state, '; '.join(f'{result_of(by_id[c])} (`{c}`{sized(c)})' for c in reading)
        later = [c for c in cands if c not in by_id]
        here = [c for c in later if c in level_ids]
        if here:
            state, text = 'not selected', f'in this level, step not selected ({ids(here)})'
        elif later:
            lv = min((level_of(c) for c in later), key=list(NAMED_LEVELS).index)
            state, text = 'not in this level', f'not in this level ({lv}: {ids([c for c in later if level_of(c) == lv])})'
        else:
            state, text = 'no step', 'no step replays it'
        small = [c for c in ran if sized(c)]
        if small:
            return 'not read back', (f'run by {ids(small)} at the size of this level{sized(small[0])}, not compared with '
                                     f'the paper' + ('' if state == 'no step' else '; ' + text))
        if ran:
            return 'not read back', f'run by {ids(ran)}, value not read back' + ('' if state == 'no step' else '; ' + text)
        return state, text

    def number_state(text, source):
        cands = []
        for d in link_targets(source):
            cands += [i for i in files.get(d, []) if i not in cands]
        return by_steps(cands, text)

    def statement_steps(replay):
        return re.findall(r'`([^`]+)`', replay.split('steps:', 1)[1]) if 'steps:' in replay else []

    exercised_states = ('passed', 'failed', 'not run', 'not read back')
    passed = sum(r.get('ok') is True for r in results)
    failed = [r for r in results if r.get('ok') is False]
    not_run = [r for r in results if r.get('ok') is None]
    started = conditions.get('started', '').replace(' ', 'T')
    total = conditions.get('seconds_total', sum(r.get('seconds', 0) for r in results))
    sdk_word = 'without the SDK (--no-sdk)' if no_sdk else 'with the SDK'
    why = sorted({'--no-sdk' if '--no-sdk' in r.get('not_run', '') else 'see § 7' for r in not_run})
    head = ('PASSED' if not failed else 'FAILED') + (
        f" ({plural(len(not_run), 'step')} not run: {', '.join(why)})" if not_run else '')
    verdict = (f"{head}: {passed} passed, {len(failed)} failed, {len(not_run)} not run; "
               f"level {level}{', steps selected' if selected else ''}, {sdk_word}.")

    per = {f: [] for f in FOLDERS}
    for r in results:
        per.setdefault(steps.get(r['id'], {}).get('folder', 'proof'), []).append(r)

    # every statement once: its information and what this run did with it
    infos, st_state, statement_rows = {}, {}, {}
    for h, folder, rows, base in statements:
        for sid, title, status, lean, replay in rows:
            infos[sid] = statement_info(sid, title, status, lean, base, work)
            statement_rows[sid] = statement_steps(replay)
            if statement_steps(replay):
                st_state[sid] = by_steps(statement_steps(replay))
            elif infos[sid]['status'].startswith('Implementation'):
                st_state[sid] = ('no step', 'Implementation: no public replay (by definition)')
            else:
                st_state[sid] = ('no step', '—')
    stated = {s for rows in (r for _, _, r, _ in statements) for *_, replay in rows for s in statement_steps(replay)}
    n_st = len(infos)
    n_st_ex = sum(s[0] in exercised_states for s in st_state.values())

    # every number once
    num_state = {row[0]: number_state(row[0], row[4]) for row in number_rows if len(row) >= 5}
    main_state = {row[0]: number_state(row[1], row[3]) for row in main_rows if len(row) >= 5}
    def count(states, s):
        return sum(v[0] == s for v in states.values())

    if keys and lv.get('article'):
        size_text = 'the article\'s: isolated up to height 238, zero numbers 1 to 100'
    elif keys:
        published = any(all(k[n] == keys[n] for n in ('isolation_height', 'zero_numbers')) for k in named.values())
        size_text = (f"isolated up to height {keys['isolation_height']}, zero numbers {keys['zero_numbers'][0]} to "
                     f"{keys['zero_numbers'][1]}: " + ('a reduced instance, compared with the values published for this '
                     'size, never with the article\'s' if published else 'beyond the published instances, checked by the '
                     'scripts and by Lean, compared with nothing published'))
    summary_table = '\n'.join([
        '| | |', '|---|---|',
        f"| Verdict | {'passed' if not failed else 'failed'} |",
        f'| Steps | {len(results)}: {passed} passed, {len(failed)} failed, {len(not_run)} not run |',
        f"| Level | {level}{' (steps selected with --step)' if selected else ''} |",
        *([f"| Settings of the level | {' · '.join(f'{k} {json.dumps(v)}' for k, v in keys.items())} |",
           f"| Size | {size_text} |"] if keys else []),
        f"| SDK | {'not used (--no-sdk)' if no_sdk else 'used'} |",
        f'| Statements of the paper | {n_st}; with a step {scope_word}: {n_st_ex} |',
        f"| Numbers of the paper (results.md § 6) | {len(num_state)}; read back by a step of this run: "
        f"{count(num_state, 'passed') + count(num_state, 'failed')} ({count(num_state, 'passed')} passed, "
        f"{count(num_state, 'failed')} failed) |",
        f'| Started | {started} |',
        f'| Duration | {fmt_s(total)} s |',
    ])

    sums = REPO / 'SHA256SUMS'
    paper_and_deposit = '\n'.join([
        '| | |', '|---|---|',
        f'| Paper | *{PAPER_TITLE}* |',
        f'| DOI (reserved) | [{PAPER_DOI}](https://doi.org/{PAPER_DOI}) |',
        f"| Source of the statements | {'`paper/source_en.zip`, sha256 `' + sha256(PAPER_ZIP) + '`: full status, named hypotheses and first sentence of each statement' if PAPER_ZIP.exists() else '`paper/source_en.zip` not present in this copy: the tables of the check (statement titles and short statuses), without the full status nor the sentence of the statement'} |",
        f"| Named hypotheses | {'`proof/HYPOTHESES.md`, sha256 `' + sha256(HYPOTHESES) + '`' if HYPOTHESES.exists() else '`proof/HYPOTHESES.md` not present in this copy: only the hypotheses that the status of the paper names'} |",
        f"| Deposit | {'`SHA256SUMS` sha256 `' + sha256(sums) + '`' if sums.exists() else '`SHA256SUMS` not present in this copy'} |",
    ])

    pk = conditions.get('packages', {})
    machine = conditions.get('machine', {})
    mathlib = ''
    manifest = REPO / 'proof' / 'lake-manifest.json'
    if manifest.exists():
        for p in json.loads(manifest.read_text(encoding='utf-8')).get('packages', []):
            if p.get('name') == 'mathlib':
                mathlib = p.get('rev', '')
    def pkg(n, v):
        if not v:
            return 'not installed'
        return f'{v}, installed, not used (--no-sdk)' if no_sdk and n.startswith('risen') else v
    seed = conditions.get('seed', '')
    env_rows = [('System', machine.get('system', '')), ('Processor', machine.get('processor', '')),
                ('CPUs', machine.get('cpus', '')), ('Python', conditions.get('python', '')),
                ('Lean', conditions.get('lean') or 'not called in this run'), ('Mathlib', mathlib or 'not read'),
                *((n, pkg(n, v)) for n, v in pk.items()),
                ('Seed', f'{seed}: reaches every step as the variable CHECK_SEED (the random draw of `kernel_boxes.py`); '
                         f'the same draw again with `--seed {seed}`')]
    environment_table = '| | |\n|---|---|\n' + '\n'.join(f'| {cell(k)} | {cell(v)} |' for k, v in env_rows)
    commands = '```text\npip install -r check/requirements.txt\ncd check\npython check.py ' + ' '.join(args) + '\n```'

    # section 4: in full only what this run exercised
    results_link = os.path.relpath(work / '_tools' / 'results' / 'results.md', work).replace(os.sep, '/')
    blocks, deviation_points = [], []
    for folder in FOLDERS:
        rs = per.get(folder, [])
        sts = [rows for h, f, rows, _ in statements if f == folder]
        nums = [row for row in number_rows if len(row) >= 5 and source_folder(row[4])[0] == folder]
        if not rs and not sts and not nums:
            continue
        b = [f'### {folder_title(folder)}', '', f'@@VIGNETTE:{folder}@@', '']
        intro = section_sentence(folder) if folder not in ('proof', '1_Framework') else ''
        if intro:
            b += [f'> {intro}', '']
        b += [f'Folder `{folder}`: ' + (plural(len(rs), 'step') + ' in this run.' if rs else 'no step in this run.')]
        ex = [sid for rows in sts for sid, *_ in rows if st_state[sid][0] in exercised_states]
        rest = [sid for rows in sts for sid, *_ in rows if st_state[sid][0] not in exercised_states]
        if ex:
            b += ['', '**Statements of the paper with a step in this run**:', '']
            for sid in ex:
                i = infos[sid]
                b.append(f"- **{sid} {i['title']}.**" + (f" {i['sentence']}" if i['sentence'] else ''))
                b.append(f"  - Status{'' if i['in_paper'] else ' (from the table of the check)'}: {i['status']}.")
                if i['hyps']:
                    b.append('  - Named hypotheses: ' + ', '.join(f'`{h}`' for h in i['hyps']) + '.')
                if i['cone_hyps']:
                    b.append('  - Also in its Lean declarations: ' + ', '.join(f'`{h}`' for h in i['cone_hyps']) + '.')
                if i['lean']:
                    b.append('  - Lean: ' + ', '.join(i['lean']) + (f" +{i['lean_more']}" if i['lean_more'] else '') + '.')
                for sid2 in statement_rows[sid]:
                    if sid2 in by_id:
                        b.append(f"  - This run: `{sid2}` {result_of(by_id[sid2])}: it checks “{cell(by_id[sid2].get('what') or steps[sid2].get('what', ''))}”"
                                 + (f" ({sized(sid2)[2:]})" if sized(sid2) else '')
                                 + (' (the statement itself: Lean).' if i['lean'] else '.'))
        if rest:
            b += ['', f"Not exercised {scope_word}: {', '.join(rest)} (see § 5)."]
        alone = [r['id'] for r in rs if r['id'] not in stated]
        if alone:
            b += ['', f"Steps of this run that no statement of the tables names: {ids(alone, 10)}; "
                      f"what they check is in the table of steps below."]
        lean_steps = [r for r in rs if r.get('group') == 'lean']
        if lean_steps:
            b += ['', '**Lean, checked by the build** (steps of group lean):', '', '| Step | What is checked | Result | Time (s) |',
                  '|---|---|---|---|']
            b += [f"| `{r['id']}` | {cell(r.get('what') or steps[r['id']]['what'])}{sized(r['id'])} | {result_of(r)} | {fmt_s(r.get('seconds', 0))} |"
                  for r in lean_steps if r['id'] in steps]
        nums_ex = [row for row in nums if num_state[row[0]][0] in exercised_states]
        if nums_ex:
            b += ['', f'**Numbers of the paper** ([`results.md`]({results_link}) § 6) whose source was run by a step of this run:', '',
                  '| Number(s) | Section of the paper | What it is | Status in results.md | This run |', '|---|---|---|---|---|']
            for row in nums_ex:
                b.append(relink(f'| {row[0]} | {row[1]} | {row[2]} | {row[3]} | {num_state[row[0]][1]} |', TOOLS / 'results', work))
        if len(nums) > len(nums_ex):
            b += ['', f'Numbers of results.md with their source in this folder, not exercised {scope_word}: '
                      f'{len(nums) - len(nums_ex)} (see § 6).']
        vals = [(r, v) for r in rs for v in r.get('values', [])]
        if vals:
            b += ['', '**Values read back from the outputs of the steps**:', '',
                  '| Step | Value | Expected by the step | Replayed | Absolute deviation | Relative deviation | Tolerance | Result |',
                  '|---|---|---|---|---|---|---|---|']
            for r, v in vals:
                d = deviation(v)
                c = v.get('check', {})
                expect = c.get('equal', c.get('round_up', c['close'][0] if 'close' in c else c.get('prefix', '> 0' if 'positive' in c else '')))
                b.append(f"| `{r['id']}` | {cell(v['label'])}{' (reduced instance)' if r.get('instance') == 'reduced' else ''} | {cell(digits(expect))} | {cell(digits(v['value']))} | "
                         f"{f'{d[0]:.3g}' if d else '—'} | {f'{d[2]:.3g}' if d and d[2] is not None else '—'} | "
                         f"{f'{d[1]:.3g}' if d else cell(check_text(c), 40)} | {'held' if v.get('ok', True) else 'did not hold'} |")
                if d:
                    deviation_points.append({'folder': folder, 'step': r['id'], 'label': v['label'], 'deviation': d[0],
                                             'tolerance': d[1], 'result': 'passed' if v.get('ok', True) else 'failed'})
        if rs:
            b += ['', '**Steps**:', '', '| Step | Cost | What is checked | X (the article\'s, at every level) | Result | Time (s) |',
                  '|---|---|---|---|---|---|']
            b += [f"| `{r['id']}` | {r.get('group', '')} | {cell(r.get('what') or steps.get(r['id'], {}).get('what', ''))}{sized(r['id'])} | "
                  f"{x_of(steps.get(r['id'], r))} | {result_of(r)} | {fmt_s(r.get('seconds', 0))} |" for r in rs]
        blocks.append('\n'.join(b))
    folders_md = '\n\n'.join(blocks)

    # section 5: the chain, every statement once, part by part in the order of the paper
    chain = [f'The parts of the paper in the order of the chain of the 16 theorems; each statement with its full status '
             f'and what this run did with it ({n_st_ex} of {n_st} with a step {scope_word}).', '']
    for h, f, rows, _ in statements:
        chain += [f'**{delatex(h or folder_title(f))}**', '']
        line = diagram_line(h)
        if line:
            chain += [f'*{line}*', '']
        chain += ['| Id | Statement | Status | This run |', '|---|---|---|---|']
        for sid, *_ in rows:
            i = infos[sid]
            chain.append(f"| {sid} | {cell(i['title'])} | {cell(i['status'])} | {cell(st_state[sid][1])} |")
        chain.append('')
    chain_md = '\n'.join(chain)

    # statistics
    secs = [r.get('seconds', 0) for r in results]
    groups = {}
    for r in results:
        g = groups.setdefault(r.get('group', ''), [0, 0, 0, 0.0])
        g[{'passed': 0, 'failed': 1, 'not run': 2}[result_of(r)]] += 1
        g[3] += r.get('seconds', 0)
    stat = ['| Folder | Steps | Passed | Failed | Not run | Time (s) | Largest relative deviation |', '|---|---|---|---|---|---|---|']
    time_data = []
    for folder in FOLDERS:
        rs = per.get(folder, [])
        if not rs:
            continue
        rels = [deviation(v)[2] for r in rs for v in r.get('values', []) if deviation(v) and deviation(v)[2] is not None]
        t = sum(r.get('seconds', 0) for r in rs)
        time_data.append({'folder': folder, 'seconds': t, 'steps': len(rs)})
        stat.append(f"| `{folder}` | {len(rs)} | {sum(result_of(r) == 'passed' for r in rs)} | {sum(result_of(r) == 'failed' for r in rs)} | "
                    f"{sum(result_of(r) == 'not run' for r in rs)} | {fmt_s(t)} | {f'{max(rels):.3g}' if rels else '—'} |")
    stat += ['', '| Step cost | Passed | Failed | Not run | Time (s) |', '|---|---|---|---|---|']
    stat += [f'| {g} | {v[0]} | {v[1]} | {v[2]} | {fmt_s(v[3])} |' for g, v in sorted(groups.items())]
    stat += ['', '| Durations | s |', '|---|---|', f'| Total | {fmt_s(total)} |',
             f'| Median step | {fmt_s(statistics.median(secs)) if secs else "—"} |', f'| Longest step | {fmt_s(max(secs)) if secs else "—"} |']
    labels = (('passed', 'read back by a step of this run, passed'), ('failed', 'read back by a step of this run, failed'),
              ('not run', 'its step not run'), ('not read back', 'its source run, the value not read back'),
              ('not selected', 'in this level, step not selected'), ('not in this level', 'not in this level'),
              ('no step', 'no step replays it'))
    stat += ['', f'Numbers of [`results.md`]({results_link}) § 6, by what this run did with them:', '',
             '| Numbers | Count |', '|---|---|'] + [f'| {w} | {count(num_state, s)} |' for s, w in labels if count(num_state, s)]
    if main_rows:
        stat += ['', f'The main numbers of the paper ([`results.md`]({results_link}) § 2):', '',
                 '| Number | Paper | Replayed | This run |', '|---|---|---|---|']
        for row in main_rows:
            if len(row) >= 5:
                stat.append(relink(f'| {row[0]} | {row[1]} | {digits(row[2])} | {main_state[row[0]][1]} |', TOOLS / 'results', work))
    axioms = []
    for r in results:
        if r.get('group') == 'lean':
            p = work / 'logs' / f"{r['id']}.txt"
            for l in p.read_text(encoding='utf-8', errors='replace').splitlines() if p.exists() else []:
                if 'axioms' in l:
                    axioms.append(f"{r['id']}: {l.strip()}")
    if axioms:
        stat += ['', '`#print axioms`, as printed by the Lean steps of this run:', '', '```text', *axioms[:200], '```']
    statistics_md = '\n'.join(stat)

    disc = []
    if not failed:
        disc.append('None.')
    for r in failed:
        disc += [f"#### `{r['id']}`", '', cell(steps.get(r['id'], {}).get('what', '')), '']
        disc += ['- `' + p.replace('`', "'").replace('\n', ' ') + '`' for p in r.get('problems', [])[:20]]
        tail = log_tail(work, r['id'])
        if tail:
            disc += ['', f'Last {LOG_TAIL} lines of `logs/{r["id"]}.txt`:', '', '```text', tail, '```']
        disc.append('')
    nr = ['None.'] if not not_run else ['| Step | Why |', '|---|---|'] + [f"| `{r['id']}` | {cell(r.get('not_run', ''))} |" for r in not_run]
    fp = ['| File | sha256 |', '|---|---|']
    for name in ('run.json', 'summary.json'):
        if (work / name).exists():
            fp.append(f'| `{name}` | `{sha256(work / name)}` |')
    if sums.exists():
        fp.append(f'| `SHA256SUMS` of the deposit | `{sha256(sums)}` |')
    unmatched = sorted(sid for sid, i in infos.items() if not i['in_paper'])
    if PAPER_ZIP.exists() and unmatched:
        fp += ['', 'Statements of the tables not found in `paper/source_en.zip` (status from the table): ' + ', '.join(unmatched) + '.']

    # figures
    figdir = work / 'report'
    figdir.mkdir(exist_ok=True)
    figs, fig_errors, f_res = {}, [], {}
    try:
        sys.path.insert(0, str(TOOLS))
        import report_figures as rf
        declared = {}                             # every declared step of a folder: those of this run with their result
        for s in steps.values():
            r = by_id.get(s['id'])
            declared.setdefault(s['folder'], []).append({'id': s['id'], 'in_level': s['id'] in level_ids,
                                                          'result': result_of(r).replace(' ', '_') if r else 'not_in_run',
                                                          'seconds': r.get('seconds', 0) if r else 0})
        f_res = {f: rf.folder_result(declared.get(f, [])) for f in FOLDERS}
        for d in time_data:
            d['result'] = f_res.get(d['folder'])
        data = {'map': (lambda a: rf.fig_map({d['folder']: rf.folder_result(d['steps']) for d in a}, None,
                                             level=level if level in NAMED_LEVELS else 'level'),
                        [{'folder': f, 'steps': declared[f]} for f in FOLDERS if f in declared]),
                'deviations': (rf.deviations_svg, deviation_points), 'time': (rf.time_svg, time_data)}
        for folder in FOLDERS:
            if f'@@VIGNETTE:{folder}@@' in folders_md:
                rs = per.get(folder, [])
                note = f"{plural(len(rs), 'step')} · {fmt_s(sum(r.get('seconds', 0) for r in rs))} s" if rs else 'no step in this run'
                data[f'v_{folder}'] = (lambda a, f=folder, n=note: rf.vignette_svg(f, f_res.get(f, 'not_run'), n), None)
        for name, (fn, arg) in data.items():
            try:
                (figdir / f'{name}.svg').write_text(fn(arg), encoding='utf-8')
                figs[name] = f'report/{name}.svg'
            except Exception as e:
                fig_errors.append(f'{name}: {type(e).__name__}: {e}')
    except ImportError as e:
        fig_errors.append(f'report_figures not available ({e})')
    finally:
        if str(TOOLS) in sys.path:
            sys.path.remove(str(TOOLS))
    if fig_errors:
        fp += ['', 'Figures not produced: ' + '; '.join(fig_errors) + '.']

    template = TOOLS / 'report_template.md'
    text = template.read_text(encoding='utf-8') if template.exists() else FALLBACK_TEMPLATE
    text = re.sub(r'\A\s*<!--.*?-->\s*', '', text, flags=re.S)   # the note of the template is not part of the report
    for folder in FOLDERS:
        v = figs.get(f'v_{folder}')
        word = f_res.get(folder, '').replace('_', ' ')
        folders_md = folders_md.replace(f'@@VIGNETTE:{folder}@@\n\n', f'![{folder}: {word}]({v})\n\n' if v else '')
    marks = {'title': f'Check report: {PAPER_TITLE}', 'verdict': verdict, 'summary_table': summary_table,
             'paper_and_deposit': paper_and_deposit, 'environment_table': environment_table, 'commands': commands,
             'folders': folders_md, 'chain': chain_md, 'statistics': statistics_md, 'discrepancies': '\n'.join(disc),
             'not_run': '\n'.join(nr), 'fingerprints': '\n'.join(fp)}
    for name in ('map', 'deviations', 'time'):
        if name in figs:
            marks[f'fig_{name}'] = figs[name]
        else:
            text = '\n'.join(l for l in text.splitlines() if '{{fig_' + name + '}}' not in l)
    for k, v in marks.items():
        text = text.replace('{{' + k + '}}', str(v))
    left = re.findall(r'\{\{[a-z_]+\}\}', text)
    if left:
        raise ValueError(f'marks of the template not filled: {sorted(set(left))}')
    report = work / 'report.md'
    report.write_text(re.sub(r'\n{3,}', '\n\n', text).rstrip() + '\n', encoding='utf-8')

    junit = work / 'junit.xml'
    write_junit(junit, results, steps, conditions, level, no_sdk, work)
    return [report, junit, *(work / p for p in figs.values())]


def write_junit(path, results, steps, conditions, level, no_sdk, work):
    """JUnit XML in the Ant/Jenkins form: testsuites > testsuite per folder > testcase per step."""
    stamp = conditions.get('started', '').replace(' ', 'T')
    host = conditions.get('machine', {}).get('system', '')
    per = {}
    for r in results:
        per.setdefault(steps.get(r['id'], {}).get('folder', 'proof'), []).append(r)
    root = ET.Element('testsuites', name='check', tests=str(len(results)),
                      failures=str(sum(r.get('ok') is False for r in results)), errors='0',
                      skipped=str(sum(r.get('ok') is None for r in results)),
                      time=f"{sum(r.get('seconds', 0) for r in results):.1f}", timestamp=stamp)
    for folder in [f for f in FOLDERS if f in per] + [f for f in per if f not in FOLDERS]:
        rs = per[folder]
        suite = ET.SubElement(root, 'testsuite', name=folder, tests=str(len(rs)),
                              failures=str(sum(r.get('ok') is False for r in rs)), errors='0',
                              skipped=str(sum(r.get('ok') is None for r in rs)),
                              time=f"{sum(r.get('seconds', 0) for r in rs):.1f}", timestamp=stamp, hostname=host)
        props = ET.SubElement(suite, 'properties')
        for k, v in (('level', level), *((k2, json.dumps(v2)) for k2, v2 in ((conditions.get('level') or {}).get('settings') or {}).items()),
                     ('no_sdk', str(no_sdk).lower()), ('seed', conditions.get('seed', '')),
                     ('python', conditions.get('python', '')), ('lean', conditions.get('lean') or '')):
            ET.SubElement(props, 'property', name=k, value=str(v))
        for r in rs:
            case = ET.SubElement(suite, 'testcase', classname=folder, name=r['id'], time=f"{r.get('seconds', 0):.1f}")
            if r.get('ok') is False:
                probs = r.get('problems', [])
                f = ET.SubElement(case, 'failure', message=(probs[0] if probs else 'discrepancy')[:500], type='discrepancy')
                f.text = '\n'.join(probs[:20]) + '\n\n' + log_tail(work, r['id'])
            elif r.get('ok') is None:
                ET.SubElement(case, 'skipped', message=r.get('not_run', 'not run'))
            if (work / 'logs' / f"{r['id']}.txt").exists():
                ET.SubElement(case, 'system-out').text = f"logs/{r['id']}.txt"
    ET.indent(root)
    ET.ElementTree(root).write(path, encoding='utf-8', xml_declaration=True)


if __name__ == '__main__':
    w = Path(sys.argv[1]) if len(sys.argv) > 1 else CHECK / '_work'
    res = json.loads((w / 'summary.json').read_text(encoding='utf-8'))
    cond = json.loads((w / 'run.json').read_text(encoding='utf-8'))
    for p in write_report(res, cond, w):
        print(p)
