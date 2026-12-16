(** OpenAI (2026), Lemma 2.10. Change of the plane of a trace. *)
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
From Federer Require Import EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import RealNormUP InnerNormInequalities HomOperatorNorm.
From OpenAI2026aer Require Import ShapeTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalProjectionTrace.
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
Local Notation HS := (hom_norm hB hB basis).
Local Notation ON := (@euclidean_operator_norm R n n).

(** Source for [aer_normal_projection_trace]: blueprint eq:lt:normal-error.
    The distance formula of lt:new-tilt and Cauchy's inequality
    give a bound for the whole change of the trace. *)
Lemma aer_normal_projection_trace (A : H) (S T : G) :
  `|IP A (P T) - IP A (P S)| <=
    Num.sqrt n%:R * ON A * (Num.sqrt 2 * Num.sqrt (aer_tilt S T)).
Proof.
have eqn : (HS (P S-P T))^+2 = 2*aer_tilt S T.
  by rewrite aer_tilt_distance mulrC divfK ?pnatr_eq0.
have gap := congr1 Num.sqrt eqn.
rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hIP _)) sqrtrM ?ler0n // in gap.
rewrite -opprB normrN -(bilBr (inner_bilinear hIP)) -gap.
apply: (le_trans (inner_cauchy hIP _ _)).
exact (ler_wpM2r (inner_norm_nonnegative hIP _) (hom_operator_norm_comparison hB hB basis A).2).
Qed.

Variables (M : set V) (y : V).
Local Notation tau := (@allard_finite_tangent_projector R n m M y).
Local Notation Tan := (norm_tangent_cone N M y).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 M) (my : M y).

(** Source for [aer_normal_tangent_bound]: blueprint eq:lt:normal-error.
    Sum the diagonal estimates in an orthonormal tangent frame. *)
Lemma aer_normal_tangent_bound (A : H) (K : R) :
  (forall w, Tan w -> N w = 1 -> `|B (A w) w| <= K) ->
  `|IP A tau| <= m%:R*K.
Proof.
move=> bound.
have [u [_ frame _ tang unit]] := @aer_tangent_frame R n m M y surface my.
have many : \sum_(i < m) K = m%:R*K by rewrite sumr_const card_ord mulr_natl.
rewrite frame frame_projector_hom_inner -many.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
exact: (bound _ (tang i) (unit i)).
Qed.
End NormalProjectionTrace.
