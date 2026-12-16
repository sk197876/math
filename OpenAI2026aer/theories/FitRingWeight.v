(** OpenAI (2026), Lemma 7.1. A weight on the larger cylinder *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From Federer Require Import NormOperatorNorm.
From Allard Require Import AllardRadialSmoothLocalisation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitRingWeight.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (R_n R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GN := (inner_norm_real_norm IP).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation field := (E -> R).
Local Notation derivative := (E -> Hom E R^o).
Local Notation C1 f := (@norm_class R E R^o N abs GN GA setT f 1%N).
Local Notation D := (@has_norm_differential R E R^o N abs setT).


(** Source for [aer_fit_radial_weight]: blueprint eq:ce:moment.
    A smooth cutoff on the Euclidean base has a uniform
    derivative bound in every direction. *)
Lemma aer_fit_radial_weight (r u : R) :
  r < u ->
  exists (f : field) (df : derivative) K, [ /\
    (forall x, N x <= r -> f x = 1),
    (forall x, u <= N x -> f x = 0),
    (forall x, 0 <= f x <= 1), C1 f &
    [ /\ (forall x, D f x (df x)), 0 <= K &
      forall x h, `|df x h| <= K*N h ] ].
Proof.
move=> ru.
pose C := @metric_closed_ball R X 0 r.
pose G := @metric_open_ball R X 0 u.
have inside : C `<=` G by move=> x cx; exact (le_lt_trans cx ru).
have [f [df [H [K [M [[_ [ch one]] [_ [kg off]] [_ pos] [smooth der] [mp bound]]]]]]] :=
  @allard_radial_smooth_localisation R m G C (@metric_open_ball_open R X 0 u)
    (@euclidean_closed_metric_ball_compact R m 0 r) inside.
exists f, df, M; split=> //.
- move=> x hx; apply: (one x); apply: (ch x).
  by rewrite /C /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
- move=> x hx; suff no : ~ K x by exact (off x no).1.
  move=> kx.
  have hit := kg x kx.
  by rewrite /G /metric_open_ball /= metric_sym inner_metric_distanceE subr0 ltNge hx in hit.
split=> // x.
exact (@norm_unit_ball_bound R E R^o N abs GN GA (df x) M (bound x)).2.
Qed.

(** Source for [aer_fit_ring_weight]: blueprint eq:ce:moment.
    The weight is one again beyond the outer radius.
    This makes the plateau identity hold for a periodic
    test everywhere, including outside the cylinder
    where the measure is restricted. *)
Theorem aer_fit_ring_weight (r u v w : R) :
  r < u -> u <= v -> v < w ->
  exists (f : field) (df : derivative) K, [ /\
    (forall x, N x <= r \/ w <= N x -> f x = 1),
    (forall x, u <= N x <= v -> f x = 0),
    (forall x, 0 <= f x <= 1), C1 f &
    [ /\ (forall x, D f x (df x)), 0 <= K &
      forall x h, `|df x h| <= K*N h ] ].
Proof.
move=> ru uv vw.
have [a [da [A [a1 a0 ar ac [ad ap ab]]]]] := aer_fit_radial_weight ru.
have [b [db [B [b1 b0 br bc [bd bp bb]]]]] := aer_fit_radial_weight vw.
pose f (x : E) := a x+(1-b x).
pose F (x : E) := da x+(0-db x).
exists f, F, (A+B); split.
- move=> x [hx|hx].
  + by rewrite /f (a1 x hx) (b1 x (le_trans hx (le_trans (ltW ru) uv))) subrr addr0.
  by rewrite /f (a0 x (le_trans uv (le_trans (ltW vw) hx))) (b0 x hx) subr0 add0r.
- by move=> x /andP[lo hi]; rewrite /f (a0 x lo) (b1 x hi) subrr addr0.
- move=> x; case: (leP (N x) v)=> [le|gt].
  + by rewrite /f (b1 x le) subrr addr0.
  rewrite /f (a0 x (le_trans uv (ltW gt))) add0r.
  have [lo hi] := andP (br x).
  by rewrite subr_ge0 hi lerBlDr lerDl.
- have inside x (_ : setT x) := norm_differential_interior (ad x).
  exact (norm_class_add ac (norm_class_subtract
    (@norm_class_constant R E R^o N abs GN GA setT 1 1 inside) bc)).
split; [|exact (addr_ge0 ap bp)|].
- move=> x; have dc := norm_differential_constant GN GA 1
    (norm_differential_interior (ad x)).
  exact (norm_differential_add GA (ad x) (norm_differential_subtract GN GA dc (bd x))).
move=> x h; rewrite /F (linD (hom_eval_linear _)) (linB (hom_eval_linear _))
  (lin0 (hom_eval_linear _)) sub0r mulrDl.
apply: le_trans (ler_normD _ _) _.
by rewrite normrN; exact (lerD (ab x h) (bb x h)).
Qed.
End FitRingWeight.
