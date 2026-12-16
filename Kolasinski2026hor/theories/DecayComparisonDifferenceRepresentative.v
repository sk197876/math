(** Kolasiński, Lemma 9.22, equation (ip:v). Choose a total
    representative of the comparison difference by assigning zero
    outside the closed base ball. The values and the differential
    on the open base ball are those of the original difference. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions Hom InnerMetric
  InnerNorm InnerNormInequalities HilbertFormCompactness CoveringFamilyUP MetricClosedBalls LipschitzUP NormDifferentialUP
  NormDifferentialLocal NormDifferentialSubtraction MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferenceRepresentative.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (s Lambda : R) (v w : X m -> X l) (Dv Dw : X m -> H).
Local Notation U := (@metric_open_ball R (X m) 0 s).
Local Notation C := (@metric_closed_ball R (X m) 0 s).
Local Notation mu := (measure_restrict Leb U).
Local Notation h x := (v x-w x).

Theorem mk2_9_22_comparison_difference_representative :
  0 < s -> is_metric_lipschitz_bound C v Lambda -> is_metric_lipschitz_bound C w Lambda ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential (N m) (N l) U v x (Dv x)] ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential (N m) (N l) U w x (Dw x)] ->
  exists (d : X m -> X l) (B : R), 0 <= B /\ 0 <= 2*Lambda /\
    (forall x, C x -> d x=h x) /\ (forall x, N l (d x) <= B) /\
    (forall x y, U x -> U y -> N l (d x-d y) <= (2*Lambda)*N m (x-y)) /\
    measure_almost_everywhere mu [set x : X m | has_norm_differential (N m) (N l) U d x (Dv x-Dw x)].
Proof.
move=> s0 lip_v lip_w actual_v actual_w.
have Lambda0 := lip_v.1.
have twice0 : 0 <= 2*Lambda := mulr_ge0 (ler0n R 2) Lambda0.
have zero_C : C 0 by rewrite /metric_closed_ball /mkset mdistxx ltW.
have UC : U `<=` C by move=> x Ux; exact: ltW Ux.
pose d x := if pselect (C x) then h x else 0.
pose B := N l (h 0)+(2*Lambda)*s.
have agrees x : C x -> d x=h x by move=> Cx; rewrite /d; case: pselect.
have lips x y : C x -> C y -> N l (h x-h y) <= (2*Lambda)*N m (x-y).
  move=> Cx Cy.
  have v_bound := lip_v.2 x y Cx Cy.
  have w_bound := lip_w.2 x y Cx Cy.
  rewrite !inner_metric_distanceE in v_bound w_bound.
  have split_difference : h x-h y = (v x-v y)-(w x-w y).
    by rewrite !opprB [w y-v y]addrC addrACA [-w x+w y]addrC.
  rewrite split_difference -mulrA mulr_natl mulr2n.
  apply: le_trans (inner_norm_triangle (IP l) _ _) _.
  by rewrite inner_normN; exact: lerD v_bound w_bound.
have B0 : 0 <= B := addr_ge0 (inner_norm_nonnegative (IP l) _) (mulr_ge0 twice0 (ltW s0)).
exists d, B; split=> //; split=> //; split=> //; split.
- move=> x; case: (pselect (C x))=> Cx.
  + rewrite agrees //.
    have limiting := lips x 0 Cx zero_C.
    have centred : N m (x-0) <= s.
      by rewrite -inner_metric_distanceE metric_sym.
    have triangle := inner_norm_triangle (IP l) (h x-h 0) (h 0).
    rewrite subrK in triangle.
    have h_bound := le_trans limiting (ler_wpM2l twice0 centred).
    rewrite /B [N l (h 0)+_]addrC.
    exact: (le_trans triangle (lerD h_bound (lexx (N l (h 0))))).
  rewrite /d; case: (pselect (C x))=> [inside|outside].
  - exact: False_rect _ (Cx inside).
  by rewrite inner_norm0.
split.
- move=> x y Ux Uy.
  have Cx := UC x Ux.
  have Cy := UC y Uy.
  by rewrite (agrees x Cx) (agrees y Cy); exact: (lips x y Cx Cy).
have measure_mu := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U.
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu actual_v actual_w)).
move=> x [diff_v diff_w].
apply: (@norm_differential_domain_agreement R (E m) (E l) (N m) (N l) (GN m) U
  (fun y => v y-w y) d x (Dv x-Dw x)).
- by move=> y Uy; exact: (esym (agrees y (UC y Uy))).
exact: (@norm_differential_subtract R (E m) (E l) (N m) (N l) (GN m) (GN l)
  U v w x (Dv x) (Dw x) diff_v diff_w).
Qed.

End DecayComparisonDifferenceRepresentative.
