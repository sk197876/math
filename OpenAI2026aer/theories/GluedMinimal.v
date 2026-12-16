(** OpenAI (2026), Proposition 7.3. Comparison with a minimal graph in the same frame *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedJet GluedMean.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedMinimal.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation Id := (hom_of_linear (linear_id (E m))).
Local Notation L := (fun z : P => j + hom_comp i z.1).
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z v := (p (Q z v)).
Local Notation phi := (@aer_glued_mean R m l T p q frame).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l)
  (GN m) (ON m l) OJ (GO m l) GJ).


(** Source for [aer_glued_minimal]: blueprint ce:fit,
    eq:ce:fit. Require the exact minimal graph equation on
    the comparison domain. *)
Definition aer_glued_minimal (A : set (X m)) (f : E m -> E l) :=
  exists F M D, fields A f F M D /\ forall x, A x -> phi (F x,M x) = 0.

Variables (A : set (X m)) (f : E m -> E l).

(** Source for [aer_glued_mean_comparison]: blueprint ce:center,
    eq:ce:geometry. Compare the resulting graph with any minimal
    fit. The estimate uses the derivative of the mean before
    projecting onto the normal plane. *)
Theorem aer_glued_mean_comparison :
  A 0 -> norm_class (GN m) (GN l) A f 3%N ->
  exists (F : E m -> H) (M : E m -> J) (D : E m -> Hom (E m) J)
    (dF : E m -> Hom (E m) (E n)) (K t : R),
    [ /\ 0 < K, 0 < t, fields A f F M D,
      (forall z, A z -> has_norm_differential (N m) (N n) A
        (fun x => phi (F x,M x)) z (dF z)) &
      forall B g k r C a, aer_glued_minimal B g ->
        (3 <= k)%N -> 0 < r <= 1 -> 0 <= C -> B `<=` A -> B a ->
        jet B (fun x => f x-g x) k r C -> N m a < t -> 2*(C/r^+3) < t ->
        N n (phi (F a,M a)) <= K*(2*(C/r^+3)) /\
          forall v, N n (dF a v) <= K*(2*(C/r^+3))*N m v ].
Proof.
move=> origin cf.
have [F [M [D fd]]] := @aer_glued_fields_exist R (E m) (E l) (N m) (N l)
  (GN m) (GN l) (ON m l) OJ (GO m l) GJ (op m l) oj A f cf.
have [dF [K [t [kp tp df compare]]]] :=
  @aer_glued_jet_substitution R (E m) (E l) (N m) (N l) (GN m) (GN l)
    (ON m l) OJ (GO m l) GJ (op m l) oj m l (e m) (e l) (he m) (he l)
    (E n) (N n) (GN n) phi A f F M D origin fd (@aer_glued_mean_class R m l T p q frame 2).
exists F,M,D,dF,K,t; split=> // B g k r C a [G [W [D0 [fg zero]]]].
exact (compare B g G W D0 k r C a fg zero).
Qed.
End GluedMinimal.
