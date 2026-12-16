(** OpenAI (2026), Lemma 7.1. Horizontal variations for the mass comparison *)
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
From Federer Require Import NormFiniteLinearBound NormRegularityLinearMaps NormDifferentialLinear
  EuclideanCoordinateMetric EuclideanCoordinateTopology FiniteCoordinates.
From OpenAI2026aer Require Import FitGraphDisplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassTests.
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
Variables (f : field) (L : derivative).
Local Notation row := (@aer_fit_row R m).
Local Notation e := (@coordinate_basis R m).
Local Notation u i := (fun x : E => f x*x i).


(** Source for [aer_fit_mass_test]: blueprint ce:fit.
    Differentiate each coordinate of the radial field
    multiplied by the test. *)
Definition aer_fit_mass_test i x :=
  scalar_vector_product_linear_term (f x) (x i : R^o) (L x) (row i).
Local Notation J := aer_fit_mass_test.

(** Source for [aer_fit_mass_test_value]: blueprint ce:fit.
    Evaluation displays the two terms in the derivative. *)
Lemma aer_fit_mass_test_value i x h :
  J i x h = f x*h i + x i*L x h.
Proof.
rewrite /J /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  (linZ (hom_eval_linear _)) hom_compE.
change (L x h*x i+f x*h i = f x*h i+x i*L x h).
by rewrite addrC [L x h*_]mulrC.
Qed.

(** Source for [aer_fit_mass_test_class]: blueprint ce:fit.
    The coordinate functions are bounded linear maps on
    the base. *)
Lemma aer_fit_mass_test_class i :
  C1 f -> (forall x, D f x (L x)) ->
  C1 (u i) /\ forall x, D (u i) x (J i x).
Proof.
move=> cf df.
have inside x (_ : setT x) := norm_differential_interior (df x).
have br := @norm_finite_linear_bounded R E R^o N abs GN GA m _ (@coordinate_basisP R m) (row i).
have cr := norm_class_linear GN GA 1 inside br.
split; first exact (norm_class_scalar_product cf cr).
move=> x; exact (norm_differential_scalar_product GN GA (df x)
  (norm_differential_linear GN GA (inside x I) br)).
Qed.

(** Source for [aer_fit_mass_test_off]: blueprint ce:fit.
    The field and its derivative vanish together away
    from the support of the test. *)
Lemma aer_fit_mass_test_off i x :
  f x = 0 -> L x = 0 -> u i x = 0 /\ J i x = 0.
Proof.
move=> eqf eqL; split; first by rewrite eqf mul0r.
apply: hom_ext=> h.
by rewrite aer_fit_mass_test_value eqf eqL (lin0 (hom_eval_linear _)) mul0r mulr0 addr0.
Qed.

(** Source for [aer_fit_mass_trace]: blueprint ce:fit.
    Taking the trace gives the divergence used in the
    derivative with respect to the radius. *)
Lemma aer_fit_mass_trace x :
  m%:R*f x+L x x = \sum_(i<m) J i x (e i).
Proof.
have radial : L x x = \sum_(i<m) x i*L x (e i).
  rewrite -{2}(euclidean_coordinate_expansion x).
  elim/big_rec2: _=> [|i a b _ ih].
  - by rewrite (lin0 (hom_linear _)).
  by rewrite (linD (hom_linear _)) (linZ (hom_linear _)) ih.
have constant : m%:R*f x = \sum_(i<m) f x
  by rewrite sumr_const card_ord mulr_natl.
rewrite radial constant -big_split; apply: eq_bigr=> i _.
by rewrite aer_fit_mass_test_value /coordinate_basis ffunE eqxx mulr1.
Qed.

Variables (r : R) (x : E).
Hypotheses (rp : 0 <= r) (fc : `|f x| <= 1)
  (lc : forall h, `|L x h| <= N h) (off : r < N x -> f x = 0 /\ L x = 0).

(** Source for [aer_fit_mass_test_bound]: blueprint ce:fit.
    The derivative of the radial test has norm bounded
    by one plus the support radius. *)
Lemma aer_fit_mass_test_bound i h :
  `|J i x h| <= (1+r)*N h.
Proof.
case: (leP (N x) r)=> [near|far].
- rewrite aer_fit_mass_test_value mulrDl.
  apply: le_trans (ler_normD _ _) _.
  rewrite !normrM; apply: lerD.
  + exact (ler_pM (normr_ge0 _) (normr_ge0 _) fc (@euclidean_coordinate_norm_bound R m i h)).
  exact (ler_pM (normr_ge0 _) (normr_ge0 _)
    (le_trans (@euclidean_coordinate_norm_bound R m i x) near) (lc h)).
have [eqf eqL] := off far.
rewrite (aer_fit_mass_test_off i eqf eqL).2 (lin0 (hom_eval_linear _)) normr0.
exact (mulr_ge0 (addr_ge0 ler01 rp) (inner_norm_nonnegative IP _)).
Qed.

(** Source for [aer_fit_mass_trace_error]: blueprint ce:fit.
    Replace each basis vector by the projected lift.
    The error is linear in the largest column error. *)
Theorem aer_fit_mass_trace_error (w : 'I_m -> E) C :
  (forall i, N (w i-e i) <= C) ->
  `|m%:R*f x+L x x-\sum_(i<m) J i x (w i)| <= m%:R*((1+r)*C).
Proof.
move=> gap.
have constant : m%:R*((1+r)*C) = \sum_(i<m) (1+r)*C
  by rewrite sumr_const card_ord mulr_natl.
rewrite aer_fit_mass_trace constant -sumrB.
apply: le_trans (ler_norm_sum _ _ _) _; apply: ler_sum=> i _.
have eqn : J i x (w i-e i) = J i x (w i)-J i x (e i) :=
  linB (hom_linear (J i x)) (w i) (e i).
rewrite -normrN opprB -eqn.
exact (le_trans (aer_fit_mass_test_bound i _) (ler_wpM2l (addr_ge0 ler01 rp) (gap i))).
Qed.
End FitMassTests.
