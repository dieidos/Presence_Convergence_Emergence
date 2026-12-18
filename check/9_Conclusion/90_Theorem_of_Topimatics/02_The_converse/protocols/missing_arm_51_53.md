# Protocol of the missing arm for ranks 51 and 53, then of the series of ranks

Protocol of 18 November 2026, written and deposited before any launch. The results will be added in a separate section at the end of the file, without altering what precedes.

## 1. The question

At ranks 51 and 53, two searches were compared on 17/11.

| Rank | With the received act | Without the act |
|---|---|---|
| 51 | strategy “bless by one lens”: rank blessed in 2 trials | strategy “lenses of the parent”: Undecided after 116 trials |
| 53 | strategy “bless by one lens”: rank blessed in 11 trials | strategy “two stable lenses”: two ordered fixed points in 12 trials |

The missing arm: the strategy “bless by one lens”, launched **without any act**. If it returns 2 and 11 trials, the act did nothing but select a strategy that succeeds just as well on its own.

## 2. Observation made on reading, before the launch

The four mandates handed to the producer on 17/11 are archived. In the arm “with the act”, the mandate of the producer is `{"lens_blessing_rank": 51}` (resp. 53). It contains neither the act, nor its fingerprint, nor any datum coming from it. The act intervenes earlier, in the choice of the query. The production itself therefore starts from the rank alone in both arms.

## 3. Deposited prediction

The producer being deterministic and its query not depending on the act, the prediction is that the missing arm returns **exactly** the same paths: 2 trials at rank 51, 11 trials at rank 53, same lenses, same counts.

## 4. What is launched

The public producer alone, `check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/05_Search_by_zero_number/search_from_zero.py`, with Python and python-flint. No binary of the engine, no act as input.

For each rank r in {51, 53}, three modes:

    python search_from_rank.py blessing r
    python search_from_rank.py parent r
    python search_from_rank.py two-lenses r

Recorded for each execution: the state returned, the number of trials, the parent recovered and its counts, the duration.

## 5. Criteria, fixed in advance

- **The act brings nothing to the production** if the mode `blessing` without an act returns, for each rank, the same state and the same number of trials as the arm “with the act” of 17/11.
- **The act brings something** if the mode `blessing` without an act requires strictly more trials, or fails, for at least one of the two ranks.
- Consistency check: the modes `parent` at rank 51 and `two-lenses` at rank 53 must give back 116 trials (Undecided) and 12 trials. Otherwise the public producer is not the one of 17/11 and the comparison is suspended.

This protocol does not measure whether an act could serve to **choose** the right strategy better than a fixed rule. For that, ranks would be needed where “bless by one lens” fails and where another strategy succeeds. The series below will tell whether any exist.

## 6. The series of consecutive ranks

After the missing arm. Ranks 1 to 60, mode `blessing`, public producer alone. For each rank: state, number of trials, parent, duration. The ranks where this mode does not conclude are relaunched in mode `methods`, and the result is recorded in the same way.

What the series must give: the number of ranks covered by a receipt of fixity, the list of ranks not concluded with their reason, and the duration of a receipt as a function of the rank. No success criterion is fixed: it is a survey.

Limit known in advance: these receipts are those of the producer. Reception by a second Hand and sealing require the engine and are not replayed here.

---

## Results of the missing arm (18 November, after deposit of the protocol)

Fingerprint of the protocol before launch: `776e5907f4cfd41e1430b94a85dc94270cafcab78657b59f2f31c567af747656`. Public producer `search_from_rank.py`, fingerprint `451cb7f4…cd10c`. Python 3.13, python-flint 0.9.0. No act as input, no binary of the engine. Outputs: `check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/05_Search_by_zero_number/results/missing_arm/`.

| Rank | Mode, without act | State | Trials | Parent | Duration |
|---|---|---|---:|---|---:|
| 51 | bless by one lens | rank blessed | 2 | 144 to 148, N = 50 and 52 | 11.9 s |
| 53 | bless by one lens | rank blessed | 11 | 148 to 152, N = 52 and 54 | 13.0 s |
| 51 | lenses of the parent | Undecided | 116 | 144 to 148 | 13.5 s |
| 53 | two stable lenses | two ordered fixed points | 12 | 148 to 152 | 17.0 s |
| 51 | two stable lenses | Undecided | 62 | 144 to 148 | 20.8 s |
| 53 | lenses of the parent | two ordered fixed points | 85 | 148 to 152 | 12.9 s |

**Consistency check.** The two references of 17/11 are recovered: 116 trials and Undecided at rank 51, 12 trials at rank 53. The producer is indeed the same.

**Verdict according to the criteria of § 5.** The prediction is verified: without an act, “bless by one lens” returns the same state and the same number of trials as with the act, 2 at rank 51 and 11 at rank 53. **The act brings nothing to the production.** What distinguishes the two arms of 17/11 is the strategy, not the knowledge of the act.

**What the two additional lines add.** At rank 51, “bless by one lens” succeeds where the two other strategies remain undecided. At rank 53, all three succeed, in 11, 12 and 85 trials. On these two ranks, the fixed rule “always bless by one lens” therefore does at least as well as any choice guided by an act.

**Consequence for the article.** The sentences “the receipt of 48 made it possible to conclude at the eleventh lens” and “what the donation of 47 changes at the next rank” must say that the act determined the choice of the strategy, and that this strategy, launched cold, gives the same path.

## Results of the series of ranks 1 to 60 (18 November)

Public extract with the rank-by-rank survey: `paper/engine/rank_series_1_60_2026-11-18.md`.

- 48 ranks blessed by a lens in a band of two, of which 38 at the first trial.
- 12 ranks in a band of count one: 1, 2, 11, 14, 17, 22, 25, 26, 29, 36, 55, 58. The lens mode returns them Undecided because there is no pair to separate. **This was indeed a limit of the mode.**
- Relaunched in the other mode, eleven are replayed as singletons in 2 to 6 trials. Rank 1 remains Undecided: its disc (radius 4) overflows the critical strip. Its band count, 0 then 1, is acquired.
- A rank costs 7 to 35 seconds, with no clear trend from rank 1 to rank 60.

**Measurement incident.** The first launch of the series had not terminated when it was relaunched from rank 18: two processes wrote into the same survey: two lines cannot be decoded (a record of rank 22 that starts with a doubled brace, and a final fragment "60}"; lines 23 and 61 of the 61 lines read with universal newlines, one record ending with a bare carriage return), the record of rank 18 is duplicated, and ranks 22 and 60 have no readable record. The second process was stopped, the raw survey kept under `survey_blessing_raw_two_writers.jsonl`, and the survey rebuilt from the per-rank output files, each written in full by its execution. The states, the trials and the counts are not affected; the durations of the duplicated part are overestimated.
