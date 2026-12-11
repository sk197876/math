(** Federer (1969), 4.2.19, p. 416, and 4.2.26, p. 432.
    The ordinary mass approximation uses the original
    Euclidean current space for any proof of full openness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP CurrentSpaces CurrentMassSealed CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed IntegralCurrentClassesUP FlatCurrentsUP
  PolyhedralCurrentUnion EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed
  NormalTopCoefficient NuApproximationStatement NuApproximationMassPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationMassTransport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).

(** Source for [nu_approximation_ordinary_flatten_mass_full]:
    the mass step at the argument of 4.2.19, pp. 416–417,
    carried to the full-domain convention used for 4.2.26. *)
Lemma nu_approximation_ordinary_flatten_mass_full
    (hFull : forall x : X, Full x -> norm_domain_interior NX Full x)
    (S : @current_space R h2 n Full hFull m)
    (hS : @is_integration_representable_current R h2 n m Full hFull S)
    (B : set XT) d rho :
  @is_rectifiable_current R h2 n Full hFull m S -> compact B ->
  @CurrentOpenAmbientVariation.value R h2 n m Full hFull S hS B = 0%E ->
  0 < d -> 0 < rho ->
  exists (P : @current_space R h2 n Full hFull m) (f g : X -> X),
    @is_integral_polyhedral_current R h2 n m Full hFull P /\
    @current_support R h2 n Full hFull m P `<=`
      @euclidean_closed_support_tube R n (@current_support R h2 n Full hFull
  m S) d /\
    @nu_approximation_near_identity R n (@current_support R h2 n Full hFull m
  S) d f g /\
    (forall x, B x -> f x = x) /\
    forall (hf : @is_locally_metric_lipschitz R XT XT Full f)
      (hSF : @is_flat_current R h2 n m Full hFull S),
      (@CurrentMass.value R h2 n m Full hFull
        (P - @CurrentFlatLipschitzPushforward.value R h2 n n m Full Full
          hFull hFull f (fun _ _ => I) hf S hSF) < rho%:E)%E.
Proof.
have eh : hFull = @normal_top_base_interior R n := Prop_irrelevance _ _.
subst hFull.
exact: (@nu_approximation_ordinary_flatten_mass R h2 n m S hS B d rho).
Qed.
End NuApproximationMassTransport.
