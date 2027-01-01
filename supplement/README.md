# Code and data for "The relative walk of two orbits of a Collatz-type map on the Gaussian integers"

Author: Giovanni Piva. Licence: CC BY 4.0.

This folder holds the scripts and the outputs behind every number in the paper that comes from a computer. The scripts were written and run by Claude, an AI model made by Anthropic, in sessions directed by the author between 30 December 2026 and 1 January 2027 (see the section "Use of AI tools" of the paper).

## Which file backs which statement

| Statement in the paper | Script | Output |
|---|---|---|
| Example 2.6 (mirror pairs): exact absorption probabilities 185/1033, 393/1033, 555/1033, 663/1033 for n = 1, i, 1+i, 2, and the samples of 40,000 pairs | `mirror_example.py` | `mirror_example.json` |
| Section 3.3, Table 2 and Conjecture 3.5 (two independent multipliers, 3,000 pairs, up to 10,000 steps, fitted line) | `two_multipliers_10000.py` | `two_multipliers_10000.json` |
| Section 4.3, first search with all paths listed, k = 1, 2, 3, on 120 rules of rank 4 and 80 of rank 3 | `finite_criterion.py`, first part | `criterion_k123.json` |
| Section 4.3, Table 3 (rank 3, floating point, k = 3, 4, 5, 40 rules) | `finite_criterion.py`, third part | `criterion_rank3.json` |
| Theorem 4.3 (exact integer certificates: the explicit rule of Proposition 4.2 at k = 1, and 120 rules of rank 4) | `finite_criterion.py`, fourth part | `certificates_rank4.json` |
| Lemma 2.1, Lemma 2.2 (one step), Proposition 2.5 (equivariance), Example 2.6 (the chain, the 19 states, the bounds around 185/1033, 393/1033, 555/1033, 663/1033, for digit strings and for starting points), Propositions 3.2 and 3.3, the zero sum of Lemma 3.1, Theorem 4.1, Propositions 4.2, 4.4 and 4.5 (all for residue classes): checked by the proof assistant Lean 4 | `relative_walk.lean` | printed by `lean` (list of axioms) |
| Section 5.6 (starting points that are not integers): all 2^16 classes for six fractional parts; 800 long orbits on the real line for each distance; the plane up to 3,200 steps, with the prediction that failed | `real_starting_points.py` | `real_starting_points.json` |
| Section 5.6, the plane up to 12,800 steps (nearest Gaussian integer, and integer parts of Re and Im) | `plane_long_run.py` | `plane_long_run.json` |
| Section 4.2, the run on orbits after Proposition 4.2 (600 points, 6,400 steps, n = 1, i, 1+i, 2) | `explicit_rule_long_run.py` | `explicit_rule_long_run.json` |
| Section 4.4: the matrices, the traces, the minors and the ratios in the proof of Proposition 4.4 (two rules of rank three), the counts on all classes for t = 1..6, and Table 4 (1,500 pairs per rule, 3,200 steps) | `rank_three_rules.py` | `rank_three_rules.json` |
| Section 5.6, the second program on all classes (Lemmas 5.3 to 5.5 and Theorem 5.2), the example in which closeness is lost, and the integer pairs in a general position | `section5_exhaustive.py` | `section5_exhaustive.json` |
| Section 5.6, Theorem 5.7(c) for β = 3+i, which has two prime factors, on all classes modulo β^4 and β^5 | `plane_two_primes.py` | `plane_two_primes.json` |
| End of the proof of Theorem 5.2 and Section 5.6, single pairs on the real line that become equal without being at the state (1, 0): the example m = −16, φ0 = 3/4, n = 13 and the counts for |m| ≤ 4096 (round 17, made after a remark of a second AI reader) | `exact_merging_exceptions.py` | `exact_merging_exceptions.json` |
| Predictions written before each computation, and their outcomes | | `predictions.md` |

## How to run

    python3 mirror_example.py            # about 2 seconds, standard library only
    python3 two_multipliers_10000.py     # about 4 minutes, needs NumPy
    python3 finite_criterion.py          # about 20 minutes, needs NumPy
    python3 real_starting_points.py      # about 1 minute, standard library only
    python3 plane_long_run.py            # about 1 minute, standard library only
    python3 explicit_rule_long_run.py    # about 5 minutes, standard library only
    python3 rank_three_rules.py          # about 3 minutes, standard library only
    python3 section5_exhaustive.py       # about 15 seconds, needs NumPy
    python3 plane_two_primes.py          # about 30 seconds, standard library only
    python3 exact_merging_exceptions.py  # about 2 seconds, standard library only

    lean relative_walk.lean              # about 1 minute, Lean 4.33.0, no library

Each script writes its output files into the current folder; the scripts added on 1 January 2027, except `exact_merging_exceptions.py`, write beside the script, or to the path given as their first argument. The runs behind the deposited files used Python 3.10.12 and NumPy 2.2.6 on Linux (x86_64). All random draws use the seed 20261231, except `plane_long_run.py` (20261232), `section5_exhaustive.py` and `rank_three_rules.py` (20270101) and `explicit_rule_long_run.py` (20270102); `plane_two_primes.py` draws nothing.

## Rerun from an empty interpreter

After the first runs, which were made in one long interactive session, each of the three scripts was run again as a separate process started from nothing, on the same machine (2, 225 and 1148 seconds). The five output files written by these runs are identical, value for value, to the deposited ones. The scripts that were rerun are the versions with Italian comments; the English versions deposited here have the same code (see "How the scripts were made") and differ only in the names of the files they write.

The two scripts of Section 5 were first run under Italian file names. The copies deposited here differ from those in two lines each (the name of the predictions file and the name of the output file). The deposited copies were then run as separate processes started from nothing (49 and 71 seconds): their two output files are identical to those of the first runs, apart from the field `seconds`.

The three scripts added on 1 January 2027 (`explicit_rule_long_run.py`, `section5_exhaustive.py`, `plane_two_primes.py`) were run once each (319, 14 and 26 seconds); the deposited outputs are the files written by those runs.

`exact_merging_exceptions.py`, added later on 1 January 2027, writes into the current folder and uses no random numbers. It was run twice (about 1 second each): the second run added two fields to the output (the value of X at the first equality and the range of its step), and every number of the first run came out the same. The deposited output is the file of the second run.

`rank_three_rules.py`, added in the afternoon of 1 January 2027, puts together in one file the cells of the first run of round 18, and adds the certificates of Proposition 4.4. It was run twice as a separate process started from nothing (about 3 minutes each). The two outputs are identical apart from the field `seconds`, and all the counts are equal to those of the first run.

## What Lean checks and what it does not

`relative_walk.lean` (6292 lines) was compiled with Lean 4.33.0 on Linux (x86_64), in its last version on 1 January 2027: exit status 0, no warning, no `sorry`. The command prints, for sixty-two of its theorems, the axioms they depend on: only `propext`, `Classical.choice` and `Quot.sound`, the three standard ones (some theorems need fewer). The file uses no external library; it defines the Gaussian integers itself.

It proves: one step of the relative walk, without denominators, in any commutative ring (`relative_walk_step`); that two points have the same first k digits exactly when they are congruent modulo β^k, for any rule with multipliers coprime to β (`Rule.digits_iff`), that every string of k digits occurs and that there are exactly q^k classes modulo β^k, one for each string (`Rule.complete_system`); that a symmetry of the rule's data is a symmetry of the map and keeps mirror pairs (`Rule.equivariant`, `mirror_orbit`); for the rule of Example 2.6, that the pair (x, x+n) follows the chain of states along every orbit (`G.orbit_state`), that a list of 19 states is closed, and that the share of digit strings of length k leading from (1, 1) to the merged state is between 185/1033 − 501·(342/500)^k and 185/1033 (`G.table_ok`, `G.hit_bounds`, `G.und_decay`, `G.mirror_example_one`), with the same count for 5^k starting points, one in each class modulo β^k (`G.points_count`, `G.mirror_example_points`), and Theorem 2.3(a) for this rule (`G.merged_exceptional`); for Proposition 4.2, that every multiplier is congruent to 1 modulo β (`G.M4_congr_one`), that the product of the norms is below 5^5 (`G.M4_contracts`), that multipliers of different classes have different norms (`G.M4_H2`), that the class modulo β is multiplicative, so that every product of multipliers is congruent to 1, and that if the relation between the two points is written without denominators as ρy = ρ'x + Δ with such products ρ, ρ', the digit of y is the digit of x plus the class of Δ (`G.cl_mul`, `G.M4_prod_cl`, `G.M4_shift`), that a product of powers of the four multipliers determines the exponents up to a unit (`G.rank_four`), and that x^T C_h x is ten times a sum of five squares, so that C_h is positive definite without Sylvester's criterion (`Cert.sos_A`, `Cert.sos_B`, `Cert.posdef`), with N_h built in Lean from the five increments of each state, whose sum is zero (`Cert.mean_zero`), with (I+J)(5I−J) = 5I (`Cert.Q_inverse`), the trace (`Cert.trace_term`) and the minors; the finite core of Lemma 3.1 for β = 2+i (`G.shift_sum`) and, for any rule, the zero sum over blocks of k steps (`Rule.disp_sum_zero`); Proposition 3.3 for any rule on a commutative ring, in the form (q^k)² ≤ k·(q·N)², where N counts, in a complete system of q^k residues modulo β^k, the points whose pair is not at (1, 0) after k steps (`Rule.rank_one_lower`, `Rule.unmerged_congr`), with the 3x+1 map on the integers as an instance (`collatz_rank_one`); and Proposition 3.2: for multipliers that differ by units the pair follows an automaton with states (ρ, δ) in the ring (`Rule.pst_spec`, `Rule.pst_eq_fold`), if the states stay in a finite list of K states then at most (q^K − 1)^a·q^r of the q^(Ka+r) classes are not merged but can still merge (`Rule.unit_ratio_decay`, `Rule.unit_ratio_dead`), and on the Gaussian integers with |m| < |β| the states with ρ a unit and |δ| ≤ B are such a list (`G.unit_ratio_closed`, `G.unit_ratio`), with the rule of Example 2.6 as an instance (`G.mirror_unit_ratio`).

Part H of the file proves the results on rank three or more. In all of them the conclusion has the same form: there is D ≥ 1 such that, at every time t, at least one class out of D modulo β^t has a pair (z, z+n) that is not in the state (1, 0), that is, the two points differ or the two products of multipliers differ. By Theorem 2.3(b), which is a hand proof, this gives f_t(n) ≤ 1 − 1/D for every t. The statements are: Theorem 4.1 for any rule on a commutative ring (`Rule.rank_three`), with a proof that differs from the one in the paper (`super_step` is its main inequality: rational numbers only, no Taylor formula, no optional stopping); the independence of the count from the system of residues (`Rule.count_complete`); Proposition 4.5 (`Rule.independent_never`, `Rule.independent_shift`, `Rule.independent_field`); a finite check for five classes and labels in Z³ (`Rule.five_never`, `Sym3.form_definite`); Proposition 4.2 from end to end, for any admissible added terms and any n ≠ 0 (`G.prop_4_2`, `G.prop_4_2_added`); Proposition 4.4(a) (`G.rank_three_rule`, with `G.MB_contracts`, `G.MB_relation`, `G.MB_rank`, `G.QB_cert`); Proposition 4.4(b), on the ordinary integers (`Z5.integers_never`, with `Z5.contracts`, `Z5.rank`, `Z5.Q_cert`). Two orbits can meet with different products of multipliers, and such a pair counts as not merged (`Z5.meet_unmerged`: T(−3) = T(−2) = −6).

It does not prove: that a class modulo β^k has density q^(−k) in large squares; Theorem 2.3 for a general rule, and with it the passage from classes to densities; the upper bound discussed after Proposition 3.3 and the value of the limit in Proposition 3.2; the two steps from Theorem 4.1 as stated in the paper to its Lean form (a real matrix Q replaced by an integer one, and the labels taken from the ratio group modulo its roots of unity); Theorem 4.3; anything in Section 5. Those are hand proofs or Python certificates, as labelled in the paper. Lean checks the proofs; that each Lean statement matches the statement in the paper was judged by the same AI model that wrote both and, for Part H, also by a second AI model (Codex, of OpenAI).

## What is exact and what is not

- `mirror_example.py`: the absorption probabilities are exact rational numbers (Python `fractions`). The sample is a Monte Carlo check of them.
- `certificates_rank4.json`: every certificate was checked in exact integer arithmetic. For each rule the file gives the number of steps `k`, the integer metric `P`, and the number of distinct covariance matrices and of states that were checked. The floating-point number `rapporto` is given for information only; the certificate does not rest on it.
- `criterion_rank3.json` (single precision) and `criterion_k123.json`: floating point, with the metric found by a random search. These are numerical results, not certificates. A better search could only raise the ratios.
- `real_starting_points.json` and `plane_long_run.json`: every orbit is computed in exact integer arithmetic. The part on all the 2^16 classes is a complete enumeration; the other parts are samples of orbits.
- `section5_exhaustive.json`: exact rational arithmetic. The parts on Lemmas 5.3 and 5.4 and on Theorem 5.2 are complete enumerations of the classes modulo 2^k; the example of closeness lost is a block of 8,192 consecutive starting points; the part on Lemma 5.5 is a sample of 300 pairs per state.
- `explicit_rule_long_run.json`: exact integer arithmetic, a sample of 600 starting points. "Merged" there means equal values.
- `rank_three_rules.json`: the certificates and the counts for t = 1..6 are exact (integers and fractions), and the counts are complete enumerations; the ratios are floating-point numbers, given for information; the long orbits are a sample of 1,500 starting points per rule, in exact integer arithmetic.
- `plane_two_primes.json`: exact integer arithmetic, a complete enumeration of the classes modulo β^4 (28 cases) and β^5 (6 cases). The exponent α of the lower bound is found numerically.
- `exact_merging_exceptions.json`: exact integer arithmetic, a complete enumeration of the starting points m + φ0 with |m| ≤ 4096, followed for 32 steps. The counts hold for this window and this number of steps only; more steps would add pairs.
- `two_multipliers_10000.json`: a measurement on 3,000 true orbits. It holds the merging time of every pair (`tempi`, −1 if the pair had not merged after 10,000 steps), so that the fractions of Table 2 can be recomputed.

## How the scripts were made

`mirror_example.py` is the code as it ran. `finite_criterion.py` and `two_multipliers_10000.py` were run with comments and printed messages in Italian; these were translated into English afterwards, and the names of the output files were changed to English. The syntax trees of the two versions were compared by a program and are equal apart from those strings. `finite_criterion.py` is the sequence of four cells in the order in which they ran. The names of the variables and the keys of the output files were left as they were, so that the deposited files are the files that the runs wrote. The only change made to an output file is the translation of the text field `nota` in `criterion_rank3.json`.

## Glossary of the Italian names

| Name | Meaning |
|---|---|
| `teoremaC` | the explicit rule of Proposition 4.2 (called Theorem C in the working notes) |
| `rango`, `rango4` | rank; the list of the rules of rank 4 |
| `famiglia` | the random family of rules |
| `regola`, `regole` | rule, rules |
| `M` | the multipliers of the classes 1 to 4, each as [real part, imaginary part] |
| `sommati` | the added terms a_c |
| `lam` | lambda, the mean logarithmic growth of the rule |
| `rapporto` | ratio tr(QΣ)/λ_max, minimised over the states |
| `base`, `best` | the ratio with the metric given by the mean covariance, and the best ratio found by the search |
| `media` | largest absolute mean displacement (must be 0) |
| `storia` | history: the ratio found at k = 1, 2, ... |
| `stati`, `matrici_distinte`, `unici` | states, distinct matrices, distinct matrices |
| `H` | order of the subgroup of the residues modulo β^k generated by the multipliers |
| `vecchio_k3` | the value at k = 3 from the first search (all states, older search) |
| `un_passo_R1` | one-step ratio on the states with R = 1 |
| `nota` | note |
| `quota_separata` | unmerged fraction after the given number of steps |
| `retta`, `intercetta`, `pendenza` | fitted line, intercept, slope of 1/fraction against ln k |
| `tempi` | merging times |
| `KMAX` | largest number of steps |
