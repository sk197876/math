(** OpenAI (2026), Lemma 7.1. Real cut-offs on concentric balls *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitConjugate FitPatches.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP
  CircularTrigonometrySealed EuclideanCoordinateMetric EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities MetricClosedBalls FiniteSeparatedMetricNetUP
  EuclideanClosedBallCompact UniformEllipticCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitBall.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation pi := (@CircularTrigonometry.half_period R).
Variable d : nat.
Local Notation t := d%:Z.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation sizeE := (inner_norm (@euclidean_inner_productP R m)).
Local Notation closed := (@metric_closed_ball R X).


(** Source for [aer_fit_ball_cutoff]: blueprint eq:ce:inverse.
    A finite net of the smaller ball supplies boxes contained
    in the larger ball. The selected cut-off has a finite
    weighted coefficient bound at the prescribed order. *)
Theorem aer_fit_ball_cutoff (s u : R) :
  0 <= s -> s < u -> u < pi ->
  exists a A, [ /\ W t a A, star a = a,
    (forall x, sizeE x <= s -> V a x = 1) &
    forall x, cube x -> V a x != 0 -> sizeE x < u ].
Proof.
move=> sp su up.
pose D := 4*(1+m%:R:R).
have dp : 0 < D by rewrite /D; have := ler0n R m; lra.
pose r := (u-s)/D.
have rp : 0 < r by rewrite /r divr_gt0 // subr_gt0.
have eqn : D*r = u-s by rewrite /r mulrC divfK // lt0r_neq0.
have budget : r+r+(m%:R:R)*(r+r) < u-s.
  rewrite -eqn /D; have mp := mulr_ge0 (ler0n R m) (ltW rp).
  by nra.
have [F0 [where0 _ cover]] := @compact_finite_separated_metric_net_exists R X 0
  (closed 0 s) r (@euclidean_closed_metric_ball_compact R m 0 s) rp.
have centre x (hit : x \in F0) : sizeE x <= s.
  have hx : mdist (0:X) x <= s := where0 x hit.
  by rewrite metric_sym inner_metric_distanceE subr0 in hx.
have room (x : E) (hit : x \in F0) i : `|x i|+r+r < pi.
  have le := le_trans (@euclidean_coordinate_norm_bound R m i x) (centre x hit).
  have pos := mulr_ge0 (ler0n R m) (ltW (addr_gt0 rp rp)).
  by lra.
have [a [A [ac plateau support]]] := @aer_fit_box_union R m d r F0 rp room.
have [b [bc real inside outside]] := @aer_fit_real_plateau R m d a A ac.
exists b,(A*A); split=> // x.
- move=> sx; apply: inside.
  have cx : cube x.
    move=> i; exact (le_lt_trans (@euclidean_coordinate_norm_bound R m i x)
      (le_lt_trans sx (lt_trans su up))).
  have hx : closed 0 s x by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
  have [c hc close] := cover _ hx.
  apply: (plateau x cx c hc)=> i.
  have cr : sizeE (x-c) <= r.
    by move: close; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  by have := le_trans (@euclidean_coordinate_norm_bound R m i (x-c)) cr; rewrite !ffunE.
move=> cx nz.
have [c [hc close]] := support x cx (outside x nz).
have dist : sizeE (x-c) <= m%:R*(r+r).
  apply: le_trans (@euclidean_norm_coordinate_sum R m (x-c)) _.
  have card : m%:R*(r+r) = \sum_(i<m) (r+r) by rewrite sumr_const card_ord -[(r+r) *+ m]mulr_natr mulrC.
  rewrite card.
  by apply: ler_sum=> i _; rewrite !ffunE; exact (ltW (close i)).
have ht := inner_norm_triangle (@euclidean_inner_productP R m) (x-c) c.
rewrite subrK in ht; have sc := centre c hc; by lra.
Qed.
End FitBall.
