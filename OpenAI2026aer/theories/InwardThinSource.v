(** OpenAI (2026), Lemma 8.1. The weighted source in normal coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  NormDifferentialLocal NormDifferentialLinear NormDifferentialArithmetic ScalarCoefficients
  NormHigherCurveDerivativeUP.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import BundleCut RadiusSquare MeanHeightCalculus ScalarWeight
  InwardCollarDepth InwardCutoffProfile InwardZeroExtension RadialKernel RadialWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardThinSource.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).
Local Notation s := (fun x : V => N x^+2).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).

(** Source for [aer_inward_radius]: blueprint eq:in:radialfield.
    In geodesic normal coordinates the squared distance to
    the centre is the square of the norm. *)
Lemma aer_inward_radius (g dg : R -> R) :
  is_norm_class_one_field abs abs setT g (fun t => coef (dg t)) ->
  exists L : V -> H, is_norm_class_one_field N abs setT (fun x => g (s x)) L /\
    forall x v, L x v = (2 * B x v)*dg (s x).
Proof.
move=> field.
have [cs ds] := @aer_radius_square_smooth R m 0.
have cg := (@norm_class_firstP R R^o R^o abs abs GA GA setT g).2 (ex_intro _ _ field).
have eqn : (fun x : V => N (x-0)^+2) = s by apply: funext=> x; rewrite subr0.
rewrite eqn in cs ds.
have comp := @norm_class_compose_on R V R^o R^o N abs abs GN GA GA
  setT setT s g 1%N (fun _ _ => I) (cs 1%N) cg.
have [L dl] := (@norm_class_firstP R V R^o N abs GN GA setT _).1 comp.
exists L; split=> // x v.
have [P [dp eval]] := ds x.
have der := @norm_differential_compose_on R V R^o R^o N abs abs GN GA GA
  setT setT s g x P (coef (dg (s x))) (fun _ _ => I) dp
  (norm_class_one_differential field I).
rewrite (norm_differential_unique GN GA (norm_class_one_differential dl I) der).
by rewrite hom_compE eval subr0.
Qed.

Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Local Notation mask r h := (aer_inward_cut r h f).
Local Notation rate r h := (aer_inward_cut_rate df r h).

(** Source for [aer_inward_mask_field]: blueprint eq:in:radialfield.
    The cutoff varies in the radial direction alone. *)
Lemma aer_inward_mask_field (r h : R) :
  exists L : V -> H, is_norm_class_one_field N abs setT (fun x => mask r h (s x)) L /\
    forall x v, L x v = (2 * B x v)*rate r h (s x).
Proof.
exact (aer_inward_radius (aer_inward_smooth_field (@aer_inward_cut_smooth R f df M profile r h))).
Qed.

Variables (p : nat) (r h : R).
Hypotheses (p3 : (3 <= p)%N) (rp : 0 < r).
Local Notation thin := (aer_inward_thin p r h f).
Local Notation ball := [set x : V | s x < r^+2].

(** Source for [aer_inward_thin_field]: blueprint in:collar.
    Both the thin weight and its derivative vanish at and beyond
    the outer sphere. Its derivative in directions orthogonal
    to the radius vanishes everywhere. *)
Lemma aer_inward_thin_field :
  exists L : V -> H, is_norm_class_one_field N abs setT (fun x => thin (s x)) L /\
    (forall x, ~ ball x -> thin (s x) = 0 /\ forall v, L x v = 0) /\
    forall x v, B x v = 0 -> L x v = 0.
Proof.
have [K [dk evalK]] := aer_inward_mask_field r (h^+2).
have [P [dp evalP]] := aer_inward_radius (aer_phi_scalar_field r p3).
have [L [dl eval]] := aer_scalar_field_product dk dp.
exists L; split=> //; split.
- move=> x out.
  have high : r^+2 <= s x by rewrite leNgt; apply/negP.
  have p1 := leq_trans (erefl true : (1 <= 3)%N) p3.
  have p2 : (0 < p.-1)%N by case: p p3=> [|p0] //; exact: ltnW.
  have ph := aer_phi_outside p1 rp high.
  have ph' := aer_phi_outside p2 rp high.
  split; first by rewrite /aer_inward_thin ph mulr0.
  by move=> v; rewrite (eval _ _ I) evalP ph ph' !mulr0 addr0.
by move=> x v orth; rewrite (eval _ _ I) evalP evalK orth !mulr0 !mul0r !mulr0 addr0.
Qed.

(** Source for [aer_inward_source]: blueprint eq:in:radialfield.
    Multiply the weight by the product of the scalar test and
    the volume density in normal coordinates. For the estimate
    of the angular derivative no radial derivative of the
    weight occurs. *)
Theorem aer_inward_source (g : V -> R) (G : V -> H) (C : R) :
  0 < C -> is_norm_class_one_field N abs ball g G ->
  (forall x, ball x -> `|g x| <= C /\ forall v, `|G x v| <= C/r*N v) ->
  exists L : V -> H, is_norm_class_one_field N abs setT (fun x => g x*thin (s x)) L /\
    forall x v, B x v = 0 -> L x v = G x v * thin (s x).
Proof.
move=> cp sg bound.
have [P [dp [off orth]]] := aer_inward_thin_field.
pose K := Num.max C (C/r).
have k0 : C <= K by rewrite /K le_max lexx.
have k1 : C/r <= K by rewrite /K le_max lexx orbT.
have cap x (ax : ball x) : `|g x| <= K /\ forall v, `|G x v| <= K*N v.
  have [val der] := bound x ax.
  split; first exact (le_trans val k0).
  move=> v; exact (le_trans (der v) (ler_wpM2r (inner_norm_nonnegative hB v) k1)).
have [L [dl eval]] := aer_inward_zero_extension (lt_le_trans cp k0) sg dp cap off.
exists L; split=> // x v perp.
by rewrite eval (orth _ _ perp) mulr0 addr0.
Qed.
End InwardThinSource.
