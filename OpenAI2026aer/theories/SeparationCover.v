(** OpenAI (2026), Proposition 4.3. Partitioning a Gaussian
    into tests on neighbouring balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.
From OpenAI2026aer Require Import GaussianRadius GaussianKernel
  InwardSignedWeight InwardProduct InwardCover InwardTent SeparationCell.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationCover.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation V := [the metricType R of X].
Variables (x : X) (s t l L : R).
Local Notation G := (@aer_gaussian R V x s m).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation K := ((4*(L+1))^+m).
Local Notation A := (4+8*K).
Local Notation c := (E 1*(1+A+1)).
Local Notation hit := (@aer_inward_hit R m (L* l)).
Hypotheses (sp : 0 < s) (lp : 0 < l) (t1 : 1 <= t) (large : 1 <= L)
  (small : L* l*(1+t) <= s).

(** Source for [aer_contact_cell_centres]: blueprint
    eq:ct:gaussian-cells. Translate a net of half balls to
    the centre of the Gaussian. Use the same mesh on the
    whole truncated ball. *)
Lemma aer_contact_cell_centres :
  exists (k : nat) (z : 'I_k -> X),
    [ /\ (forall i, mdist x (z i) <= t*s),
      (forall y, mdist x y <= t*s -> exists i, mdist (z i) y <= l/2),
      k%:R* l^+m <= 8^+m*(t*s)^+m &
      forall y, \sum_i hit (z i) y <= K ].
Proof.
have tn := le_trans ler01 t1.
have ln := le_trans ler01 large.
have ts := mulr_ge0 tn (ltW sp).
have ls : l <= s.
  apply: le_trans _ small.
  have e := ler_peMl (ltW lp) large.
  have lo : 1 <= 1+t by rewrite lerDl.
  exact (le_trans e (ler_peMr (mulr_ge0 ln (ltW lp)) lo)).
have lr := le_trans ls (ler_peMl (ltW sp) t1).
have [k [u cover]] := @aer_inward_cover_exists R m l lp (t*s) (t*s) L
  (introT andP (conj ts (lexx _))) ln lr.
pose z := fun i => x+u i.
have eqn i y : mdist (z i) y = mdist (u i) (y-x).
  by rewrite !inner_metric_distanceE /z opprB [x+u i]addrC addrA.
exists k,z; split.
- move=> i; rewrite metric_sym eqn subrr inner_metric_distanceE subr0.
  exact (aer_inward_cover_range cover i).
- move=> y; rewrite metric_sym inner_metric_distanceE=> ny.
  have [i near] := aer_inward_cover_hits cover ny.
  by exists i; rewrite eqn.
- exact (aer_inward_cover_total cover).
move=> y; apply: le_trans _ (aer_inward_cover_count cover (y-x)).
by apply: ler_sum=> i _; rewrite /hit /aer_inward_hit eqn.
Qed.

(** Source for [aer_contact_cell_partition]: blueprint
    eq:ct:gaussian-cells and eq:ct:cell-sum. Each piece
    divided by c times the central Gaussian is a unit test.
    The sum before normalisation is dominated by the Gaussian
    everywhere and equals it on the truncated ball. *)
Theorem aer_contact_cell_partition :
  exists (k : nat) (z : 'I_k -> X) (w : 'I_k -> X -> R),
    [ /\ (forall i, mdist x (z i) <= t*s),
      (forall y, \sum_i hit (z i) y <= K),
      (forall i, aer_inward_signed_weight (z i) l (w i)),
      (forall y, \sum_i c*G (z i)*w i y <= G y) &
      forall y, mdist x y <= t*s -> \sum_i c*G (z i)*w i y = G y ].
Proof.
have [k [z [centres cover _ count]]] := aer_contact_cell_centres.
pose theta := @aer_inward_piece R V l k z.
pose H := fun i y => hit (z i) y.
have hp i y : 0 <= H i y by rewrite /H /hit /aer_inward_hit; case: ifP=> _; lra.
have on i y : aer_inward_tent l (z i) y <> 0 -> 1 <= H i y.
  move=> ne; rewrite /H /hit /aer_inward_hit.
  case: (leP (mdist (z i) y) (L* l))=> // far.
  have le := ler_peMl (ltW lp) large.
  exfalso; apply: ne; apply: aer_inward_tent_off; move: lp; lra.
have tn := le_trans ler01 t1.
have an : 0 <= A.
  have kn := exprn_ge0 m (mulr_ge0 (ler0n R 4)
    (addr_ge0 (le_trans ler01 large) ler01)).
  by lra.
have lo : l*(1+t) <= s.
  apply: le_trans _ small.
  exact (ler_wpM2r (addr_ge0 ler01 tn) (ler_peMl (ltW lp) large)).
have each i : exists w : X -> R, aer_inward_signed_weight (z i) l w /\
    forall y, E 1*G (z i)*(1+A+1)*w y = theta i y*G y.
  apply: (@aer_cell_signed R V m x (z i) s t l sp lp tn lo (centres i) A
    (theta i) an (@aer_inward_piece_bounds R V l lp k z i)).
  - move=> y far; apply: aer_inward_piece_off; move: lp; lra.
  exact (@aer_inward_piece_difference R V l lp k z K H count hp on i).
have [w ok] := choice each.
exists k,z,w; split=> //; first by move=> i; exact (ok i).1.
- move=> y.
  have eqn i : c*G (z i)*w i y = theta i y*G y.
    by rewrite [E 1*_ * _]mulrAC (ok i).2.
  under eq_bigr do rewrite eqn.
  rewrite -mulr_suml; apply: (ler_piMl (ltW (aer_gaussian_positive x m sp y))).
  rewrite /theta /aer_inward_piece -mulr_suml.
  have dp := lt_le_trans lp (@aer_inward_denominator_lower R V l k z y).
  by rewrite ler_pdivrMr // mul1r /aer_inward_denominator le_max lexx orbT.
move=> y inside.
have eqn i : c*G (z i)*w i y = theta i y*G y.
  by rewrite [E 1*_ * _]mulrAC (ok i).2.
under eq_bigr do rewrite eqn.
by rewrite -mulr_suml /theta (@aer_inward_piece_sum R V l lp k z y (cover y inside)) mul1r.
Qed.
End SeparationCover.
