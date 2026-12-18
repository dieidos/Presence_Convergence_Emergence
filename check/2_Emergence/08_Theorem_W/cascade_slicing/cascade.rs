// Exploratory cascade. For each listed j, add primes in order until the saving, less the cell remainder, exceeds d.
// Input: "m delta d", then m lines "w frac128 log", then the j list.
// Output: number of candidates, those that never exceed d, the smallest final saving, its j, the largest number of primes used.
use std::env;
use std::fs;

fn main() {
    let txt = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    let mut t = txt.split_whitespace();
    let m: usize = t.next().unwrap().parse().unwrap();
    let delta: f64 = t.next().unwrap().parse().unwrap();
    let dd: f64 = t.next().unwrap().parse().unwrap();
    let (mut w, mut f, mut l) = (vec![], vec![], vec![]);
    for _ in 0..m {
        w.push(t.next().unwrap().parse::<f64>().unwrap());
        f.push(t.next().unwrap().parse::<u128>().unwrap());
        l.push(t.next().unwrap().parse::<f64>().unwrap());
    }
    const TAU: f64 = 6.283185307179586;
    let (mut n, mut bad, mut worst, mut worstj, mut used) = (0u64, 0u64, f64::INFINITY, 0u128, 0usize);
    for tok in t {
        let j: u128 = tok.parse().unwrap();
        let (mut sav, mut d, mut m2, mut out, mut i) = (0.0f64, 0.0f64, 0.0f64, f64::NEG_INFINITY, 0usize);
        while i < m {
            let th = (j.wrapping_mul(f[i]) >> 64) as u64 as f64 / 18446744073709551616.0 * TAU;
            sav += w[i] * (1.0 - th.cos());
            d += w[i] * l[i] * th.sin();
            m2 += w[i] * l[i] * l[i];
            out = sav - d.abs() * delta / 2.0 - m2 * delta * delta / 8.0;
            i += 1;
            if out > dd {
                break;
            }
        }
        if i > used {
            used = i;
        }
        if out <= dd {
            bad += 1;
        }
        if out < worst {
            worst = out;
            worstj = j;
        }
        n += 1;
    }
    println!("n={} bad={} worst={} j={} used={}", n, bad, worst, worstj, used);
}
