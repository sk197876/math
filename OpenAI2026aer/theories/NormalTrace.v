(** OpenAI (2026), Lemma 7.1 and Lemma 8.2, blueprint
    eq:ce:normaltrace and eq:in:normalflux. Divergence of the
    normal displacement in a nearest point tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.

From Federer Require Import RealNormUP InnerNormInequalities HomOperatorNorm.

From OpenAI2026aer Require Import LiftBlocks LiftMixed ShapeInverse.

From mathcomp Require Import constructive_ereal ereal.
From Federer Require Import EuclideanSubmanifoldUP TangentConeUP NormalConeUP
  NormDifferentialUP NormClassOneUP NormRegularity NormMetric NormMetricScaleContinuity
  NormRegularityOperations NormDifferentialArithmetic NormDifferentialLinear NormOpenDomainLaws
  NormBoundedLinearTopology InnerNormTopologyAdapters CurrentClassOneCompactPlateau CurrentMapDifferential
  NormDifferentialDirectional NormDifferentialSubtraction.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal NearestPointContinuity.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightCurvatureSecondForm HeightShapeOperator HeightCurvatureBound.
From OpenAI2026aer Require Import ShapeTrace NearestTube NearestDifferential.
From OpenAI2026aer Require Import DisplacementTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalTrace.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Local Notation adj L := (hom_of_linear (inner_adjoint hB hB basis (hom_as_linear L))).
Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation pi := (@federer1959_nearest_point R n).
Local Notation ON := (@euclidean_operator_norm R n n).
Variables (S W : set X) (k : R).
Local Notation p := (pi (closure S)).
Local Notation z := (fun x : X => x-p x).
Hypothesis tube : @aer_nearest_tube R n m S W k.
Local Notation surface := (aer_tube_manifold tube).

(** Source for [aer_displacement_field]: blueprint ce:fit.
    Both fields are of class one on the same tube. *)
Lemma aer_displacement_field :
  exists D F : V -> H,
    [ /\ is_norm_class_one_field N N W p D,
      is_norm_class_one_field N N W z F &
      forall x, W x -> F x = Id - D x ].
Proof.
have [cp cz] := aer_nearest_class_one tube.
have [D dp] := (norm_class_firstP GN GN W p).1 cp.
have [F dz] := (norm_class_firstP GN GN W z).1 cz.
exists D,F; split=> // x wx.
have inside := (norm_class_continuous cp wx).1.
have bounded : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> v; rewrite hom_of_linearE mul1r.
have di := @norm_differential_linear R V V N N GN GN W x Id inside bounded.
have diff := norm_differential_subtract GN GN di (norm_class_one_differential dp wx).
exact: (norm_differential_unique GN GN (norm_class_one_differential dz wx) diff).
Qed.

Variable x : X.
Hypothesis wx : W x.
Local Notation y := (p x).
Local Notation sy := (aer_tube_range tube wx).
Local Notation plane := (@aer_tangent_plane R n m S y surface sy).
Local Notation cform := (@is_local_second_fundamental_form R n S y).
Local Notation hmean := (@allard_is_finite_mean_curvature R n m S y).

(** Source for [aer_normal_trace]: blueprint ce:fit,
    eq:ce:normaltrace. Retain the scalar product with mean
    curvature for the weighted estimate in Lemma 8.2. *)
Theorem aer_normal_trace (D : H) (T : G) (b : V -> V -> V) (h : V) :
  has_norm_differential N N W p x D -> cform b -> hmean h ->
  `|IP (Id-D) (P T) - (aer_tilt plane T - B h (z x))| <=
    m%:R * (2 * (k * N (z x)) ^+ 2) + 2 * (k * N (z x)) * aer_tilt plane T.
Proof.
move=> diff form mean.
have [A [L [toS fixed sym pair [curvature small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S W k tube x wx D diff b form.
have trace := @aer_shape_trace R n m S y surface sy b h form mean A (z x) fixed pair.
have [/andP[_ ck] _] := aer_tube_form_norm tube wx form.
have bound := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB (z x)) ck).
have a0 : 0 <= ON A := hom_operator_norm_nonnegative _ _ _ _.
have e0 := (andP (aer_tilt_trace_square plane T).1).1.
rewrite formula -trace.
apply: (le_trans (@aer_displacement_trace R n m plane T A L toS fixed sym small inv inv').2).
apply: lerD.
- apply: ler_wpM2l; first exact: ler0n.
  apply: ler_wpM2l; first exact: ler0n.
  exact: (lerXn2r 2 a0 (le_trans a0 bound) bound).
by apply: ler_wpM2r=> //; rewrite ler_wpM2l ?ler0n.
Qed.
End NormalTrace.
