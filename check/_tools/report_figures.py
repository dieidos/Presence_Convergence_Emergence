"""Figures of the check report (check/_work/report.md), standard library only.

Pure functions: each returns the text of one self-contained SVG; report.py writes it into check/_work/report/.
The SVGs follow the light or dark scheme of the reader (prefers-color-scheme) and use the same style as the
readme_map and readme_check plates: system-ui, ui-monospace, the chart colours of the folders, the lilac band,
the dieidos logo. One figure, one message.

    map_svg(folders, level=None)       the diagram of the 16 theorems, each folder by its result
    deviations_svg(points)             every 'close' number: deviation / tolerance, log scale, by folder
    time_svg(folders)                  time per folder
    vignette_svg(folder, result, note) opening of a folder section: where it sits in the diagram, its result

folders (map_svg): [{"folder": "5_The_P_cycle", "steps": [{"id", "in_level", "result", "seconds"}]}], every
declared step of each folder, in the order of the check, with "proof" for the Lean steps outside check/.
in_level is the answer of in_level() of check.py for the run's level (six settings; costs fast /
moderate / slow); result is 'passed', 'failed' or 'not_run' ('not_in_run' for a step of the level left out of
the run). A folder is 'failed' if one step failed, 'passed' if one passed, otherwise 'out_of_level' when no
step is in the level, else 'not_run'.
"""
import math
from pathlib import Path

# --- the folders, in the order of the check ------------------------------------------------------------
# folder -> (title, chart colour, theorems of the diagram)
FOLDERS = {
    '1_Framework': ('Framework', 'A', ['T1']),
    '2_Emergence': ('Emergence', 'A', ['T16']),
    '3_Enumerating_the_zeros': ('Enumerating the zeros', 'C', []),
    '4_Entry_before_P': ('Entry before P', 'G', ['T2', 'T3']),
    '5_The_P_cycle': ('The P cycle', 'P', ['T4', 'T5', 'T6', 'T7']),
    '6_The_C_cycle': ('The C cycle', 'C', ['T8', 'T9', 'T10', 'T11']),
    '7_The_E_cycle': ('The E cycle', 'E', ['T12', 'T13', 'T14', 'T15']),
    '7z_The_engine': ('The engine', 'A', []),
    '8_AF': ('AF', 'A', []),
    '9_Conclusion': ('Conclusion', 'A', []),
    'proof': ('The Lean proof', 'A', []),
}
ORDER = list(FOLDERS)
# chart of the check plate: (border, fill, ink)
CH = dict(A=('#8C6AA8', 'rgba(207,175,231,.22)', '#8C6AA8'), P=('#E3BC3F', 'rgba(255,217,102,.16)', '#B8901E'),
          C=('#8FAADC', 'rgba(143,170,220,.16)', '#5F7FB8'), E=('#A9D18E', 'rgba(169,209,142,.20)', '#6E9E52'),
          G=('#999999', 'none', '#7a7a7a'))
RED = '#C0392B'
WORD = {'passed': 'passed', 'failed': 'failed', 'not_run': 'not run', 'out_of_level': 'out of level'}
# the diagram of the 16 theorems (paper, fig. 4), coordinates of topimatics_16.json
NODES = {'T1': (220, 90), 'T2': (220, 220), 'T3': (470, 220), 'T4': (220, 360), 'T5': (470, 360), 'T6': (220, 500),
         'T7': (470, 500), 'T13': (220, 680), 'T8': (620, 630), 'T9': (890, 630), 'T10': (620, 830), 'T11': (890, 830),
         'T15': (430, 990), 'T12': (1040, 990), 'T14': (740, 1190), 'T16': (220, 1150)}
EDGES = [('T2', 'T3'), ('T2', 'T4'), ('T4', 'T5'), ('T4', 'T6'), ('T5', 'T7'), ('T6', 'T7'), ('T7', 'T13'), ('T7', 'T8'),
         ('T8', 'T9'), ('T8', 'T10'), ('T9', 'T11'), ('T10', 'T11'), ('T13', 'T15'), ('T15', 'T16'), ('T15', 'T14'),
         ('T11', 'T12'), ('T12', 'T14')]
OWNER = {t: f for f, (_, _, ts) in FOLDERS.items() for t in ts}
E_EDGES = {('T7', 'T13'), ('T13', 'T15'), ('T15', 'T14'), ('T11', 'T12'), ('T12', 'T14')}

SANS = 'system-ui, -apple-system, Segoe UI, sans-serif'
LIGHT = '.t{fill:#1f1f1f}.s{fill:#5f5f5f}.n{fill:#ffffff}.e{stroke:#9a9a9a}.g{stroke:#e3e3e3}.f{fill:#C0392B}'
DARK = '.t{fill:#e6edf3}.s{fill:#9198a1}.n{fill:#0d1117}.e{stroke:#7d8590}.g{stroke:#30363d}.f{fill:#ff7b72}'
STYLE = (f'<style>{LIGHT}@media (prefers-color-scheme: dark){{{DARK}}}'
         '.m{font-family:ui-monospace,Consolas,monospace;font-size:12px;font-weight:600}'
         '.mr{font-family:ui-monospace,Consolas,monospace;font-size:12px}</style>')
LOGO = ('<path d="m31.125 39.332c-2.3047-2.3047-6.6602-2.6172-9.7344-0.69922-1.4297 0.89453-2.3047 2.1133-2.6289 3.3945l-0.023438 0.007812s-0.55469 1.4961 0.48047 3.2305c0.039062 0.066406 0.078125 0.12891 0.12109 0.19141 0.14453 0.21875 0.32422 0.4375 0.52734 0.66016 0.046874 0.050781 0.074218 0.10937 0.125 0.16016 0.023437 0.023437 0.058593 0.042968 0.082031 0.066406 0.078125 0.078125 0.12891 0.15234 0.21484 0.23047 2.25 2.0273 9.4609 13.113 24.336 18.559 0.28516 0.10547 2.418 0.56641 1.6953-0.13281-2.6523-2.5547-9.8594-11.973-12.844-20.863 0 0-0.71875-3.6523-2.3516-4.8047" fill="#ffd965"/><path d="m121.95 29.328c0.66797-2.2617-0.96094-4.4805-3.6328-4.957-1.3984-0.25-2.7969 0.035156-3.918 0.67578l-0.003907-0.003906s-16.98 10.312-22.852 21.734c-10.832 21.078-0.62891 6.6875-0.62891 6.6875s14.129-15.895 20.809-18.117c6.6758-2.2266 7.9336-3.0742 8.7539-3.9062v-0.003906c0.69922-0.55859 1.2266-1.2773 1.4727-2.1094" fill="#a9d18e"/><path d="m128.84 53.688c-0.035156-0.007812-0.070313-0.011719-0.10156-0.019531-0.12109-0.011719-0.23828-0.039063-0.35938-0.042969-4.7266-0.60547-15.371 0.16797-39.348 7.2188-6.4922 1.9102-7.168 0.81641-13.27 3.0156-1.5117 0.54688-4.3672 2.0742-9.2461 2.6836-2.7891 0.34375-3.2461-1.1641-9.7969 0.30469-19.191 4.3008-28.328 3.75-32.609 4.2617-16.516 1.9805-18.918 8.957-16.629 8.4922 3.0352-0.61328 15.559-2.0547 25.879-1.5977 4.6328 0.20703 7.6523 0.23047 16.281-0.96875 0.95312-0.13281 6.6094-1.9141 7.5742-2.0625 0.86719-0.12891 7.3516-0.19922 8.2188-0.33984 6.9219-1.1328 8.543-1.6641 14.109-3.3477 12.461-3.7656 41.953-4.1523 48.668-5.6836 3.918-0.40234 6.8203-3.4023 6.4844-6.7031-0.28516-2.7656-2.7617-4.8398-5.8555-5.2109" fill="#cfafe7"/><path d="m70.223 49.352c-0.67188-2.6133-1.6289-4.8945-1.2812-10.289 0.23828-3.6641 1.7109-12.582 1.3516-13.73-0.003907-0.003906-0.007813-0.003906-0.007813-0.007812-0.039062-0.94531-0.69531-1.8711-1.8594-2.4258-1.8242-0.86328-4.1836-0.48438-5.2734 0.84766-0.32031 0.39062-0.48047 0.81641-0.52344 1.25h-0.007812s0.003906 0.046875 0.003906 0.070312c-0.011719 0.22266 0.003906 0.44531 0.058594 0.66797 0.23438 2.668 0.23047 11.957 0.36719 14.375 0.31641 5.7227 2.5977 10.523 3.1016 13.551 0.67578 4.0703-0.75781 9.7227 0.69531 9.0391 1.4531-0.67969 4.3125-9.6797 3.375-13.348" fill="#8faadc"/><path d="m36.922 108.19c-1.7891 2.7227-5.9922 3.9102-9.3906 2.6523-1.582-0.58203-2.6875-1.6016-3.2617-2.7891h-0.027343s-0.84375-1.3555-0.17969-3.2617c0.023438-0.074219 0.046875-0.14062 0.074219-0.21094 0.10156-0.24609 0.23047-0.49609 0.38281-0.75781 0.039063-0.058594 0.054688-0.12109 0.09375-0.17969 0.019531-0.027343 0.046875-0.054687 0.066407-0.082031 0.0625-0.089844 0.09375-0.17578 0.16406-0.26562 1.793-2.4453 6.6055-14.762 20.07-23.109 0.25781-0.16016 2.25-1.043 1.6836-0.21484-2.0781 3.0391-7.2266 13.723-8.3477 23.035 0 0 0.035156 3.7188-1.3281 5.1836" fill="#ffd965"/><path d="m127.98 99.57c1.1094 2.0781-0.03125 4.582-2.5547 5.5898-1.3164 0.52734-2.7461 0.53516-3.9727 0.13281l-0.003907 0.003906s-18.719-6.6562-26.781-16.652c-14.879-18.445-1.9727-6.4219-1.9727-6.4219s17.059 12.699 24.047 13.527c6.9922 0.82422 8.3945 1.3984 9.3672 2.0508v0.003907c0.79688 0.40234 1.4609 1 1.8711 1.7656" fill="#a9d18e"/><path d="m65.84 92.734c-0.19922 2.7617-0.75 5.2617 0.59375 10.559 0.91016 3.5977 4.0352 12.148 3.8789 13.379 0 0.003906 0 0.003906-0.003906 0.007813 0.13281 0.95312-0.35938 2.0273-1.4336 2.8516-1.6836 1.2852-4.1367 1.4531-5.4844 0.37891-0.39453-0.3125-0.63281-0.70703-0.75781-1.125h-0.007812s-0.007812-0.046875-0.007812-0.070312c-0.054688-0.22266-0.078126-0.44531-0.0625-0.67969-0.25781-2.7148-1.9609-11.977-2.2695-14.422-0.73047-5.7812 0.69531-11.094 0.64844-14.23-0.0625-4.2188-2.5508-9.5195-0.95703-9.1758s6.1367 8.6523 5.8633 12.527" fill="#8faadc"/>')


def _esc(s):
    return str(s).replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def _look(folder, s):
    """(border, fill, ink, opacity) of a folder for its result: its own colour when passed, red when failed,
    faded when not run or out of level."""
    bd, fl, ink = CH[FOLDERS[folder][1]]
    if s == 'failed':
        return RED, 'rgba(192,57,43,.10)', RED, 1.0
    if s == 'passed':
        return bd, fl, ink, 1.0
    if s == 'out_of_level':                      # the whole folder, fill included, at 30 %
        return bd, fl if fl != 'none' else 'rgba(153,153,153,.12)', ink, 0.3
    return bd, 'none', ink, 0.35                 # not run: hollow


def _dash(s, own=''):
    """Outline of a folder: its own (4_Entry_before_P is dashed, as in the paper), whatever its result."""
    return own


def _svg(W, H, body, label):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
            f'font-family="{SANS}" role="img" aria-label="{_esc(label)}">\n{STYLE}\n' + '\n'.join(body) + '\n</svg>\n')


def _header(a, W, kick, title, sub, pill):
    """Band, kicker, title, subtitle, pill and logo, as on the plates of the check."""
    a(f'<rect x="0" y="0" width="{W}" height="6" fill="#CFAFE7"/>')
    a(f'<text x="0" y="32" font-size="13" font-weight="500" letter-spacing=".78" fill="#8C6AA8">{_esc(kick)}</text>')
    a(f'<text class="t" x="0" y="56" font-size="20" font-weight="600">{_esc(title)}</text>')
    a(f'<text class="s" x="0" y="75" font-size="13">{_esc(sub)}</text>')
    pw = 7.2 * len(pill) + 24
    px = W - 34 - 12 - pw
    a(f'<rect x="{px:.1f}" y="25" width="{pw:.1f}" height="22" rx="11" fill="none" stroke="#8C6AA8" stroke-width="1.5"/>')
    a(f'<text x="{px + pw / 2:.1f}" y="40" font-size="12" fill="#8C6AA8" text-anchor="middle">{_esc(pill)}</text>')
    a(f'<g transform="translate({W - 34},19) scale({34 / 141.73:.5f})">{LOGO}</g>')


def _write(out_dir, name, svg):
    if out_dir is None:
        return svg
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    (out / name).write_text(svg, encoding='utf-8')
    return name


def _diagram(a, status, S, OX, OY, r=13, labels=True, only=None):
    """The 16-theorem diagram; each part drawn in the look of its folder's result.
    only: if given, the folder to show in full, the rest in a neutral thin grey (vignettes)."""
    X = lambda n: OX + NODES[n][0] * S
    Y = lambda n: OY + NODES[n][1] * S

    def look(f):
        if only is not None and f != only:
            return '#9a9a9a', 'none', '#9a9a9a', 0.35
        return _look(f, status.get(f, 'not_run'))

    zones = [('1_Framework', ['T1']), ('4_Entry_before_P', ['T2', 'T3']), ('5_The_P_cycle', ['T4', 'T5', 'T6', 'T7']),
             ('6_The_C_cycle', ['T8', 'T9', 'T10', 'T11'])]
    pad = max(22 * S / 0.46, 6.5)
    for f, ns in zones:
        bd, fl, ink, op = look(f)
        xs = [X(n) for n in ns]; ys = [Y(n) for n in ns]
        x0, x1, y0, y1 = min(xs) - pad, max(xs) + pad, min(ys) - pad, max(ys) + pad
        own = ' stroke-dasharray="5 3"' if FOLDERS[f][1] == 'G' and (only is None or f == only) else ''
        dash = own if only is not None else _dash(status.get(f, 'not_run'), own)
        a(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" rx="{12 * S / 0.46:.1f}" '
          f'fill="{fl}" stroke="{bd}" stroke-width="1.5" opacity="{op}"{dash}/>')
        if labels:
            a(f'<text class="m" x="{x1 + 8:.1f}" y="{(y0 + y1) / 2 + 4:.1f}" fill="{ink}" opacity="{max(op, .6)}">{f}/</text>')
            _word(a, x1 + 8, (y0 + y1) / 2 + 19, status.get(f, 'not_run'))
    sw = 2.2 if labels else 2.0
    for u, v in EDGES:
        if (u, v) == ('T15', 'T16'):
            continue
        if (u, v) in E_EDGES:
            bd, fl, ink, op = look('7_The_E_cycle')
            a(f'<line x1="{X(u):.1f}" y1="{Y(u):.1f}" x2="{X(v):.1f}" y2="{Y(v):.1f}" stroke="{ink}" stroke-width="{sw}" opacity="{op}"/>')
        else:
            a(f'<line class="e" x1="{X(u):.1f}" y1="{Y(u):.1f}" x2="{X(v):.1f}" y2="{Y(v):.1f}" stroke-width="{sw * .64:.2f}"/>')
    bd, fl, ink, op = look('8_AF')
    a(f'<line x1="{X("T15"):.1f}" y1="{Y("T15"):.1f}" x2="{X("T16"):.1f}" y2="{Y("T16"):.1f}" stroke="{ink}" '
      f'stroke-width="{sw * .9 if labels else 2.6:.2f}" stroke-dasharray="{max(6 * S / 0.46, 3.5):.1f} {max(4 * S / 0.46, 2):.1f}" opacity="{op}"/>')
    for n in NODES:
        f = OWNER[n]
        bd, fl, ink, op = look(f)
        a(f'<circle class="n" cx="{X(n):.1f}" cy="{Y(n):.1f}" r="{r}" stroke="{ink}" stroke-width="2" opacity="{max(op, .6)}"/>')
        if labels:
            a(f'<text class="t" x="{X(n):.1f}" y="{Y(n) + 4:.1f}" font-size="11" font-weight="700" text-anchor="middle">{n}</text>')
    if labels:
        mx, my = (X('T15') + X('T16')) / 2, (Y('T15') + Y('T16')) / 2
        bd, fl, ink, op = look('8_AF')
        a(f'<text class="m" x="{mx + 4:.1f}" y="{my + 22:.1f}" fill="{ink}" opacity="{max(op, .6)}">8_AF/</text>')
        _word(a, mx + 4, my + 37, status.get('8_AF', 'not_run'))
        bd, fl, ink, op = look('7_The_E_cycle')
        a(f'<text class="m" x="{X("T13") + 20:.1f}" y="{Y("T13") + 4:.1f}" fill="{ink}" opacity="{max(op, .6)}">7_The_E_cycle/</text>')
        _word(a, X('T13') + 20, Y('T13') + 19, status.get('7_The_E_cycle', 'not_run'))
        bd, fl, ink, op = look('2_Emergence')
        a(f'<text class="m" x="{X("T16"):.1f}" y="{Y("T16") + 30:.1f}" fill="{ink}" opacity="{max(op, .6)}" text-anchor="middle">2_Emergence/</text>')
        _word(a, X('T16'), Y('T16') + 45, status.get('2_Emergence', 'not_run'), 'middle')
    return X, Y


def _word(a, x, y, s, anchor='start'):
    """The result in words, under a folder name; red and bold when failed."""
    cls, w = ('f', '700') if s == 'failed' else ('s', '400')
    a(f'<text class="{cls}" x="{x:.1f}" y="{y:.1f}" font-size="12" font-weight="{w}" text-anchor="{anchor}">{WORD[s]}</text>')


# --- figure 1: the map --------------------------------------------------------------------------------
def fig_map(status, out_dir, level=''):
    """status: {folder: 'passed' | 'failed' | 'not_run' | 'out_of_level'}; missing folders are 'not_run'."""
    st = {f: status.get(f, 'not_run') for f in ORDER}
    n = {k: sum(1 for v in st.values() if v == k) for k in WORD}
    W, H = 640, 800
    body = []
    a = body.append
    sub = f'Folders: {n["passed"]} passed · {n["failed"]} failed · {n["not_run"]} not run · {n["out_of_level"]} out of level'
    _header(a, W, 'CHECK · RESULT BY FOLDER', 'Where the run passed', sub, (level or 'map').capitalize())
    fy0, fy1 = 92, 702
    bd, fl, ink, op = _look('9_Conclusion', st['9_Conclusion'])
    a(f'<rect x="1" y="{fy0}" width="{W - 2}" height="{fy1 - fy0}" rx="12" fill="none" stroke="{ink}" stroke-width="1.2" opacity="{op}"/>')
    a(f'<text class="m" x="{W - 12}" y="{fy1 - 25}" fill="{ink}" opacity="{max(op, .6)}" text-anchor="end">9_Conclusion/</text>')
    _word(a, W - 12, fy1 - 10, st['9_Conclusion'], 'end')
    _diagram(a, st, 0.46, -30, 78)
    # the folders outside the diagram
    y = fy1 + 22
    a(f'<text class="s" x="0" y="{y + 4}" font-size="13">Outside the diagram</text>')
    x = 150
    for f in ('3_Enumerating_the_zeros', '7z_The_engine', 'proof'):
        bd, fl, ink, op = _look(f, st[f])
        w = 7.4 * (len(f) + 1) + 22
        a(f'<rect x="{x}" y="{y - 14}" width="{w:.1f}" height="26" rx="12" fill="{fl}" stroke="{bd}" stroke-width="1.5" opacity="{op}"{_dash(st[f])}/>')
        a(f'<text class="m" x="{x + 11}" y="{y + 4}" fill="{ink}" opacity="{max(op, .6)}">{f}/</text>')
        _word(a, x + w / 2, y + 30, st[f], 'middle')
        x += w + 16
    # legend
    y = H - 20
    a(f'<text class="s" x="0" y="{y + 4}" font-size="13">Legend</text>')
    x = 50
    for s, (bd, fl, op) in (('passed', ('#8FAADC', 'rgba(143,170,220,.16)', 1)), ('failed', (RED, 'rgba(192,57,43,.10)', 1)),
                            ('not_run', ('#8FAADC', 'none', .35)), ('out_of_level', ('#8FAADC', 'rgba(143,170,220,.16)', .3))):
        a(f'<rect x="{x}" y="{y - 8}" width="22" height="14" rx="4" fill="{fl}" stroke="{bd}" stroke-width="1.5" opacity="{op}"{_dash(s)}/>')
        lab = 'passed, in the colour of its folder' if s == 'passed' else WORD[s]
        a(f'<text class="s" x="{x + 30}" y="{y + 4}" font-size="13">{lab}</text>')
        x += 30 + 6.3 * len(lab) + 24
    return _write(out_dir, 'map.svg', _svg(W, H, body, 'Result of the check by folder, on the diagram of the 16 theorems'))


# --- vignette: the opening of a folder section --------------------------------------------------------
def fig_vignette(folder, s, out_dir, counts=''):
    """Band in the folder's colour, its number and title, its result, and where it sits in the diagram.
    counts: an optional short line, e.g. '12 steps · 87 numbers'."""
    title, key, ths = FOLDERS[folder]
    bd, fl, ink = CH[key]
    W, H = 760, 104
    body = []
    a = body.append
    a(f'<rect x="0" y="0" width="{W}" height="6" fill="{bd}"/>')
    num = folder.split('_', 1)[0] if folder != 'proof' else 'LEAN'
    a(f'<text x="0" y="34" font-size="13" font-weight="500" letter-spacing=".78" fill="{ink}">'
      f'{"" if folder == "proof" else "FOLDER "}{_esc(num.upper())} · {_esc(title.upper())}</text>')
    a(f'<text class="m" x="0" y="58" fill="{ink}">{"proof/Proof" if folder == "proof" else "check/" + _esc(folder)}/</text>')
    line = ', '.join(ths) if ths else {'8_AF': 'edge T15 → T16', '9_Conclusion': 'the whole diagram',
                                         'proof': 'the Lean declarations of every theorem'}.get(folder, 'outside the diagram')
    a(f'<text class="s" x="0" y="80" font-size="13">{_esc(line)}{(" · " + _esc(counts)) if counts else ""}</text>')
    # result pill
    word = WORD[s]
    pw = 7.2 * len(word) + 26
    px = W - 96 - 16 - pw
    pc = RED if s == 'failed' else (ink if s == 'passed' else '#9a9a9a')
    tcl = ' class="f"' if s == 'failed' else f' fill="{pc}"'
    a(f'<rect x="{px:.1f}" y="26" width="{pw:.1f}" height="24" rx="12" fill="{"rgba(192,57,43,.10)" if s == "failed" else "none"}" '
      f'stroke="{pc}" stroke-width="1.5"/>')
    a(f'<text x="{px + pw / 2:.1f}" y="42" font-size="12" font-weight="{"700" if s == "failed" else "400"}" '
      f'{tcl} text-anchor="middle">{word}</text>')
    # where it sits: the diagram in small, this folder in its colour
    S, ox, oy = 0.072, W - 98, 12
    if folder == '9_Conclusion':
        a(f'<rect x="{W - 90}" y="14" width="88" height="88" rx="8" fill="{fl}" stroke="{bd}" stroke-width="1.5"/>')
    _diagram(a, {folder: 'passed'}, S, ox, oy, r=3.2, labels=False, only=folder if ths or folder == '8_AF' else 'none')
    if folder in ('3_Enumerating_the_zeros', '7z_The_engine', 'proof'):   # outside the diagram: a chip beside it
        a(f'<rect x="{W - 132}" y="78" width="26" height="16" rx="6" fill="{fl}" stroke="{bd}" stroke-width="1.5"/>')
    return _write(out_dir, f'v_{folder}.svg', _svg(W, H, body, f'Folder {folder}: {word}'))


# --- figure 2: the gaps -------------------------------------------------------------------------------
def _ratio(r):
    """gap / tolerance of one compared number, or None when the number is not a float compared to a tolerance."""
    if r.get('ratio') is not None:
        return float(r['ratio'])
    p, q = r.get('published'), r.get('recomputed')
    if not isinstance(p, (int, float)) or not isinstance(q, (int, float)) or isinstance(p, bool):
        return None
    tol = max(float(r.get('rel_tol') or 0) * abs(p), float(r.get('abs_tol') or 0))
    gap = abs(q - p)
    if tol <= 0:
        return 0.0 if gap == 0 else math.inf
    return gap / tol


def fig_gaps(rows, out_dir):
    """rows: list of dicts {folder, label, published, recomputed, rel_tol, abs_tol, kind} or {folder, ratio}.
    A float compared to a tolerance is drawn at gap / tolerance (log scale; 1 = the tolerance); an exact
    agreement sits in the '= 0' column. The other comparisons (exact, prefix, sign, rounding: kind != 'close')
    are counted on the left."""
    lanes = {}
    for r in rows:
        f = r['folder']
        L = lanes.setdefault(f, {'pts': [], 'other': 0, 'other_bad': 0})
        q = _ratio(r) if r.get('kind', 'close') == 'close' else None
        if q is None:
            L['other'] += 1
            L['other_bad'] += 1 if r.get('status') == 'failed' else 0
        else:
            L['pts'].append((max(q, 1.0001) if r.get('status') == 'failed' and q <= 1 else q, r.get('label', '')))
    order = [f for f in ORDER if f in lanes] + [f for f in lanes if f not in FOLDERS]
    lo, hi = -16, 1                                           # decades of the axis
    W = 760
    x0, x1, xz = 300, W - 20, 262                             # axis, and the '= 0' column
    X = lambda q: x0 + (min(max(math.log10(q), lo), hi) - lo) / (hi - lo) * (x1 - x0)
    lane_h, top = 46, 128
    H = top + lane_h * len(order) + 74
    n_pts = sum(len(L['pts']) for L in lanes.values())
    n_out = sum(1 for L in lanes.values() for q, _ in L['pts'] if q > 1)
    n_oth = sum(L['other'] for L in lanes.values())
    body = []
    a = body.append
    _header(a, W, 'CHECK · THE NUMBERS OF THE PAPER', 'Every replayed number, against its tolerance',
            f'{_n(n_pts - n_out, "number")} within tolerance, {n_out} beyond' + (f' · {n_oth} exact comparisons' if n_oth else ''),
            'Deviations')
    # axis
    for d in range(lo, hi + 1):
        x = X(10.0 ** d)
        a(f'<line class="g" x1="{x:.1f}" y1="{top - 8}" x2="{x:.1f}" y2="{top + lane_h * len(order)}" stroke-width="1"/>')
        if d % 3 == 0 or d == hi:
            lab = '1' if d == 0 else ('10' if d == 1 else f'10{_sup(d)}')
            a(f'<text class="s" x="{x:.1f}" y="{top - 14}" font-size="12" text-anchor="middle">{lab}</text>')
    xt = X(1.0)
    a(f'<line x1="{xt:.1f}" y1="{top - 8}" x2="{xt:.1f}" y2="{top + lane_h * len(order)}" stroke="{RED}" stroke-width="1.5"/>')
    a(f'<text class="f" x="{xt - 6:.1f}" y="{top - 30}" font-size="12" text-anchor="end">tolerance</text>')
    a(f'<text class="s" x="{xz:.1f}" y="{top - 14}" font-size="12" text-anchor="middle">= 0</text>')
    a(f'<text class="s" x="{(x0 + xt) / 2:.1f}" y="{top - 30}" font-size="12" text-anchor="middle">deviation / tolerance</text>')
    for i, f in enumerate(order):
        y = top + i * lane_h
        L = lanes[f]
        key = FOLDERS.get(f, ('', 'G', []))[1]
        bd, fl, ink = CH[key]
        if i % 2 == 0:
            a(f'<rect x="0" y="{y}" width="{W}" height="{lane_h}" fill="{fl if fl != "none" else "rgba(153,153,153,.08)"}" opacity=".6"/>')
        a(f'<text class="m" x="8" y="{y + 19}" fill="{ink}">{_esc(f)}/</text>')
        oth = (f' · {L["other"]} exact' if L['other'] else '') + (f', {L["other_bad"]} failed' if L['other_bad'] else '')
        n_bad = sum(1 for q, _ in L['pts'] if q > 1)
        a(f'<text class="{"f" if n_bad else "s"}" x="8" y="{y + 36}" font-size="12">{_n(len(L["pts"]), "number")}'
          f'{f", {n_bad} beyond" if n_bad else ""}{oth}</text>')
        for j, (q, lab) in enumerate(sorted(L['pts'])):
            yy = y + 10 + (_jit(f, j, lab) * (lane_h - 20))
            if q == 0:
                x = xz + (_jit(lab, j, f) - .5) * 18
            else:
                x = X(q)
            bad = q > 1
            col = RED if bad else ink
            a(f'<circle cx="{x:.1f}" cy="{yy:.1f}" r="{4 if bad else 3.2}" fill="{col}" fill-opacity="{1 if bad else .7}">'
              f'<title>{_esc(lab)}</title></circle>')
    yb = top + lane_h * len(order) + 30
    a(f'<text class="s" x="0" y="{yb}" font-size="13">Each dot: |replayed value − value of the paper| divided by the tolerance '
      f'its step declares in steps/*.json.</text>')
    a(f'<text class="s" x="0" y="{yb + 18}" font-size="13">Left of the red line: within that tolerance.</text>')
    return _write(out_dir, 'gaps.svg', _svg(W, H, body, 'Gap over tolerance of every replayed number, by folder'))


def _n(k, word):
    return f'{k} {word}' + ('' if k == 1 else 's')


def _sup(d):
    return ''.join('⁰¹²³⁴⁵⁶⁷⁸⁹'[int(c)] if c.isdigit() else '⁻' for c in str(d))


def _jit(*k):
    """Deterministic vertical spread of the dots, in [0, 1)."""
    h = 2166136261
    for c in '|'.join(map(str, k)):
        h = ((h ^ ord(c)) * 16777619) & 0xffffffff
    return (h % 1000) / 1000


# --- figure 3: time per folder ------------------------------------------------------------------------
def _dur(s):
    s = float(s)
    if s < 60:
        return f'{s:.0f} s' if s >= 10 else f'{s:.1f} s'
    m, s = divmod(round(s), 60)
    if m < 60:
        return f'{m} min {s:02d} s'
    h, m = divmod(m, 60)
    return f'{h} h {m:02d} min'


def fig_time(rows, out_dir):
    """rows: list of (folder, seconds, status) in the order of the check."""
    rows = [(r[0], float(r[1] or 0), r[2], r[3] if len(r) > 3 else None) for r in rows]
    W = 760
    lane_h, top = 30, 112
    H = top + lane_h * len(rows) + 30
    tot = sum(r[1] for r in rows)
    tmax = max([r[1] for r in rows] + [1])
    x0, x1 = 230, W - 110
    body = []
    a = body.append
    _header(a, W, 'CHECK · DURATION', 'Time spent in each folder', f'{_dur(tot)} in all, in the order of the check', 'Time')
    for i, (f, t, s, n) in enumerate(rows):
        y = top + i * lane_h
        key = FOLDERS.get(f, ('', 'G', []))[1]
        bd, fl, ink, op = _look(f, s) if f in FOLDERS else (*CH['G'], 1)
        a(f'<text class="m" x="0" y="{y + 15}" fill="{ink}" opacity="{max(op, .55)}">{_esc(f)}/</text>')
        if s in ('not_run', 'out_of_level'):
            a(f'<text class="s" x="{x0}" y="{y + 15}" font-size="12">{WORD[s]}</text>')
            continue
        w = max((x1 - x0) * t / tmax, 2)
        a(f'<rect x="{x0}" y="{y + 3}" width="{w:.1f}" height="16" rx="4" fill="{fl if fl != "none" else "rgba(153,153,153,.15)"}" '
          f'stroke="{bd}" stroke-width="1.5"/>')
        a(f'<text class="{"f" if s == "failed" else "s"}" x="{x0 + w + 8:.1f}" y="{y + 15}" font-size="12">{_dur(t)}'
          f'{" · " + _n(n, "step") if n else ""}{" · failed" if s == "failed" else ""}</text>')
    return _write(out_dir, 'time.svg', _svg(W, H, body, 'Time spent in each folder of the check'))


# --- the interface of report.py: pure functions returning the SVG text --------------------------------
def folder_result(steps):
    """Result of a folder from its declared steps: their result in this run and their in_level flag."""
    rs = [st.get('result') for st in steps]
    if 'failed' in rs:
        return 'failed'
    if 'passed' in rs:
        return 'passed'
    if steps and not any(st.get('in_level', True) for st in steps):
        return 'out_of_level'
    return 'not_run'


def map_svg(folders, level=None):
    """folders: [{"folder", "steps": [{"id", "in_level", "result", "seconds"}]}]; level: the name shown in the pill."""
    return fig_map({d['folder']: folder_result(d.get('steps', [])) for d in folders}, None, level=level or '')


def deviations_svg(points):
    """points: [{"folder", "step", "label", "deviation", "tolerance", "result"}], the 'close' checks only."""
    rows = []
    for p in points:
        dv, tol = abs(float(p.get('deviation') or 0)), float(p.get('tolerance') or 0)
        q = (0.0 if dv == 0 else math.inf) if tol <= 0 else dv / tol
        rows.append({'folder': p['folder'], 'label': f"{p.get('step', '')}: {p.get('label', '')}", 'ratio': q,
                     'status': p.get('result'), 'kind': 'close'})
    if not rows:
        W, H = 760, 130
        body = []
        _header(body.append, W, 'CHECK · THE NUMBERS OF THE PAPER', 'No number compared to a tolerance in this run',
                'The steps that compare a number of the paper to its tolerance were not run at this level', 'Deviations')
        return _svg(W, H, body, 'No number compared to a tolerance in this run')
    return fig_gaps(rows, None)


def time_svg(folders, results=None):
    """folders: [{"folder", "seconds", "steps", "result" (optional)}] in the order of the check;
    results: optional {folder: result}. Without a result, a folder with time is drawn as passed."""
    results = results or {}
    def res(d):
        return d.get('result') or results.get(d['folder']) or ('passed' if d.get('seconds') else 'not_run')
    return fig_time([(d['folder'], d.get('seconds', 0), res(d), d.get('steps')) for d in folders], None)


def vignette_svg(folder, result, note=''):
    """Opening of a folder section; note: a short line, e.g. '79 steps · 31 min 30 s'."""
    return fig_vignette(folder, result, None, counts=note)
