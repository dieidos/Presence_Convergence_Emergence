// Complete Fincke-Pohst enumeration with conservative floating-point pruning.
// Lists every integer vector x with |sum x_i b_i|^2 <= R2, up to safe over-inclusion, and writes
// the j coordinate of those with jlo <= |j| <= jhi. No trigonometry here: candidates are
// evaluated in balls by the caller. Input is written by cert053.py.
//
// Error budget at level i, with u = 2^-53 and n <= 64:
// - mu_ki is within 2u relative of the exact value (ball midpoint rounded to double);
// - the centre sums n products, so its error is at most (2n + 2) u sum |x_k mu_ki|: `eta` uses
//   4 n * 2.3e-16 >= that, plus 1e-15 for the empty and near-zero cases;
// - nrm is a lower bound on the exact value, written as such;
// - each level lowers the discarded squared distance by a relative 1e-15 and inflates the
//   remainder by a relative 1e-15, both far above the 3u of the operations involved.
use std::env;
use std::fs;
use std::io::Write;

struct Ctx {
    n: usize,
    mu: Vec<Vec<f64>>,
    nrm: Vec<f64>,
    jc: Vec<i128>,
    jlo: i128,
    jhi: i128,
    budget: u64,
    nodes: u64,
    aborted: bool,
    leaves: u64,
    out: Vec<i128>,
    x: Vec<i64>,
}

impl Ctx {
    fn rec(&mut self, i: usize, rem: f64) {
        self.nodes += 1;
        if self.nodes > self.budget {
            self.aborted = true;
            return;
        }
        let (mut center, mut abs_sum) = (0.0f64, 0.0f64);
        for k in (i + 1)..self.n {
            let t = self.x[k] as f64 * self.mu[k][i];
            center -= t;
            abs_sum += t.abs();
        }
        let eta = 4.0 * self.n as f64 * 2.3e-16 * abs_sum + 1e-15;
        let rad = (rem.max(0.0) / self.nrm[i]).sqrt() * (1.0 + 1e-15);
        let lo = (center - rad - eta).ceil() as i64;
        let hi = (center + rad + eta).floor() as i64;
        let mut v = lo;
        while v <= hi {
            self.x[i] = v;
            let df = ((v as f64 - center).abs() - eta - 1e-15 * (1.0 + (v as f64).abs())).max(0.0);
            let d = df * df * self.nrm[i] * (1.0 - 1e-15);
            if d <= rem {
                if i == 0 {
                    let mut j: i128 = 0;
                    for k in 0..self.n {
                        j += self.x[k] as i128 * self.jc[k];
                    }
                    self.leaves += 1;
                    let aj = if j < 0 { -j } else { j };
                    if aj >= self.jlo && aj <= self.jhi {
                        self.out.push(aj);
                    }
                } else {
                    self.rec(i - 1, (rem - d) * (1.0 + 1e-15));
                    if self.aborted {
                        self.x[i] = 0;
                        return;
                    }
                }
            }
            v += 1;
        }
        self.x[i] = 0;
    }
}

fn main() {
    let path = env::args().nth(1).unwrap();
    let outp = env::args().nth(2).unwrap();
    let txt = fs::read_to_string(path).unwrap();
    let mut t = txt.split_whitespace();
    let n: usize = t.next().unwrap().parse().unwrap();
    let r2: f64 = t.next().unwrap().parse().unwrap();
    let budget: u64 = t.next().unwrap().parse().unwrap();
    let jlo: i128 = t.next().unwrap().parse().unwrap();
    let jhi: i128 = t.next().unwrap().parse().unwrap();
    let mut nrm = vec![0.0; n];
    for i in 0..n {
        nrm[i] = t.next().unwrap().parse().unwrap();
        assert!(nrm[i] > 0.0);
    }
    let mut jc = vec![0i128; n];
    for i in 0..n {
        jc[i] = t.next().unwrap().parse().unwrap();
    }
    let mut mu = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..i {
            mu[i][j] = t.next().unwrap().parse().unwrap();
        }
    }
    let mut c = Ctx { n, mu, nrm, jc, jlo, jhi, budget, nodes: 0, aborted: false, leaves: 0, out: vec![], x: vec![0; n] };
    c.rec(n - 1, r2);
    c.out.sort();
    c.out.dedup();
    let mut f = fs::File::create(outp).unwrap();
    for j in &c.out {
        writeln!(f, "{}", j).unwrap();
    }
    println!("complete={} nodes={} leaves={} in_range={}", !c.aborted, c.nodes, c.leaves, c.out.len());
}
