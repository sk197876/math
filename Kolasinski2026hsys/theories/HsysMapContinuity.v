(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure), second sentence: "Since u and Du are Borel
    maps, the integrands in 3.3 are Borel functions." The integrands are
    continuous functions of u(x) and Du(x); this file proves the
    continuity of A ↦ A^*, A ↦ A ∘ A^* and A ↦ J(A) on Hom(R^n, R^{n+1})
    (Federer 1.7.4, 1.7.9, 1.8.1) and the measurability of x ↦ B(F(x),
    G(x)) for an inner product B on a finite dimensional space and μ
    measurable F, G (Federer 2.3.2(4)(9)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormMetricScaleContinuity InnerProductUP InnerNorm InnerProductLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis HomInner HomCompositionDeterminant
  InnerMetric InnerSpaceCountableBase InnerOwnNormTopology HomeomorphismUP
  HomeomorphicCountableBase CountableOpenBaseUP CountableBaseMeasurablePair
  NormBoundedBilinearUP BoundedBilinearContinuity InnerNormalizationSmooth
  InnerCauchy RealMetricBackground ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair MeasureUP
  MeasurableFunctionUP MeasurablePostcomposition MeasurableGraphEquivalence
  MeasureStepIntegralIdentification SummableRealFunctionUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic Adjoint AdjointUP AdjointLaws
  OperatorNorm HomOperatorNorm EuclideanHomOperator EuclideanHomCompositionBound
  EuclideanHomInnerCharts ExteriorPowers ExteriorMaps ExteriorNorm
  HodgeMaps HodgeIsometry ExteriorHomogeneousProducts ExteriorDeterminant
  EuclideanLinearMaps ExteriorGrading FiniteExteriorPowers InnerExterior
  InnerExteriorPositivity
  ExteriorMapNormContinuity EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity.
From DPGPR Require Import DgprMichaelSimon DgprHomNorms.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InnerPairing.
Variable R : realType.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable k : nat.
Variable b : 'I_k -> V.
Hypothesis hb : is_basis b.
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NT := (real_norm_metric_space hN).

(** Source for [hsys_inner_pairing_measurable]: Federer 2.3.2(4), p. 73,
    and 2.3.2(9), p. 74: if F and G are μ measurable maps into a finite
    dimensional inner product space, then [x ↦ B(F(x), G(x))] is μ
    measurable, since the space has a countable base (2.5.14) and B is
    continuous. The proof is that of [dgpr_hom_pairing_measurable] of
    DPGPR for a general inner product space. *)
Lemma hsys_inner_pairing_measurable (T : choiceType) (mu : set T -> \bar R)
    (hm : is_measure mu) (F G : T -> V) :
  is_measure_measurable_function mu
    (partial_function_total (fun x => (F x : NT))) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (G x : NT))) ->
  is_measure_measurable_function mu
    (real_total_integrand (fun x => B (F x) (G x))).
Proof.
move=> hF hG.
have [U hU] : exists U : nat -> set NT, is_countable_open_base U.
  have [U hU] := inner_space_countable_open_base hB hb.
  have hHomeo := inner_own_norm_homeomorphism hB.
  exists (fun i => U i).
  exact: (homeomorphic_countable_base (homeomorphism_left_inverse hHomeo)
    (homeomorphism_right_inverse hHomeo) (homeomorphism_continuous hHomeo)
    (homeomorphism_inverse_continuous hHomeo) hU).
have hp := countable_base_measurable_pair hm hU hU hF hG.
have hc : continuous
    (fun p : (NT * NT)%type => (B p.1 p.2 : real_line_metric R)).
  apply: dgpr_real_norm_line_continuous.
  have h1 : continuous (fun p : (NT * NT)%type => (p.1 : NT)).
    by move=> p; apply: cvg_fst.
  have h2 : continuous (fun p : (NT * NT)%type => (p.2 : NT)).
    by move=> p; apply: cvg_snd.
  exact: (@bounded_bilinear_continuous_factors R _ _ R^o _ _ _ hN hN
    (@scalar_absolute_value_norm R) B (inner_product_norm_bounded_bilinear hB)
    _ (fun p : (NT * NT)%type => p.1) (fun p : (NT * NT)%type => p.2) h1 h2).
have hbor := measurable_function_borel_postcomposition hm hp
  (continuous_borel_function hc).
apply: (@measurable_partial_real_embedding R T mu hm).
apply: (@measurable_function_graph_equivalent R T _ mu _ _ _ hbor) => x z.
split=> [[[u v] [[hu hv] he]]|he]; last by exists (F x, G x); split; [split|].
have hu' : F x = u := hu.
have hv' : G x = v := hv.
by change (B (F x) (G x) = z); rewrite hu' hv'.
Qed.

End InnerPairing.

Section MapContinuity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation dotX := (@euclidean_inner_product R n).
Local Notation dotZ := (@euclidean_inner_product R n.+1).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation NZ := (inner_norm hZ).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation HZX := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hZ hX heZ))).
Local Notation HZZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hZ hZ heZ))).
Local Notation HOP := (real_norm_metric_space
  (@euclidean_operator_norm_is_norm R n n.+1)).

(** Source for [hsys_adjointE]: Federer 1.7.4, p. 30:
    x • A^*(y) = A(x) • y. *)
Lemma hsys_adjointE (A : Hom X Z) x y :
  dotX x (hsys_adjoint A y) = dotZ (A x) y.
Proof.
rewrite /hsys_adjoint hom_of_linearE.
by rewrite (inner_adjointP hX hZ heX (hom_as_linear A)) hom_as_linearE.
Qed.

(** Source for [hsys_adjointB]: Federer 1.7.4, p. 30: the adjoint is
    linear, (A - B)^* = A^* - B^*. *)
Lemma hsys_adjointB (A B : Hom X Z) :
  hsys_adjoint (A - B) = hsys_adjoint A - hsys_adjoint B.
Proof.
have hsub (V W : lmodType R) (f g : Hom V W) v : (f - g) v = f v - g v.
  have -> : f - g = f + (-1) *: g by rewrite scaleN1r.
  by rewrite hom_addE hom_scaleE scaleN1r.
apply: hom_ext => y; apply: (inner_vectors_ext hX) => x.
have hbX := inner_bilinear hX.
have hbZ := inner_bilinear hZ.
rewrite hsub hsys_adjointE hsub -!scaleN1r !(bilDr hbX) !(bilZr hbX).
by rewrite !(bilDl hbZ) !(bilZl hbZ) !hsys_adjointE.
Qed.

(** Source for [hsys_adjoint_norm]: Federer 1.7.4 and 1.7.9: |A^*| = |A|
    ([dgpr_hom_norm_adjoint] of DPGPR). *)
Lemma hsys_adjoint_norm (A : Hom X Z) :
  hom_norm hZ hX heZ (hsys_adjoint A) = hom_norm hX hZ heX A.
Proof. exact: dgpr_hom_norm_adjoint. Qed.

(** Source for [hsys_adjoint_continuous]: Federer 1.7.4 and 1.7.9:
    A ↦ A^* is a linear isometry, hence continuous. *)
Lemma hsys_adjoint_continuous :
  continuous (fun A : HXZ => (hsys_adjoint A : HZX)).
Proof.
apply: (metric_fixed_lipschitz_continuous ler01) => A B.
rewrite !real_norm_metric_distanceE mul1r -hsys_adjointB.
by have := hsys_adjoint_norm (A - B); rewrite /hom_norm => ->.
Qed.

(** Source for [hsys_comp_norm]: Federer 1.7.6 and 1.7.9:
    |A ∘ C| <= ‖A‖ |C| <= |A| |C| ([dgpr_hom_norm_comp_left],
    [hom_operator_norm_comparison]). *)
Lemma hsys_comp_norm (A : Hom X Z) (C : Hom Z X) :
  hom_norm hZ hZ heZ (hom_comp A C) <=
    hom_norm hX hZ heX A * hom_norm hZ hX heZ C.
Proof.
apply: le_trans (dgpr_hom_norm_comp_left hZ hX hZ heZ heX C A) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: (hom_operator_norm_comparison hX hZ heX A).1.
Qed.

(** Source for [hsys_AAstar_norm]: Kolasiński (2026), 3.4:
    |A ∘ A^*| <= ‖A‖ |A| <= |A|^2. *)
Lemma hsys_AAstar_norm (A : Hom X Z) :
  hom_norm hZ hZ heZ (hom_comp A (hsys_adjoint A)) <= hsys_hom_norm A ^+ 2.
Proof.
by apply: le_trans (hsys_comp_norm _ _) _; rewrite hsys_adjoint_norm
  hsys_hom_normE expr2.
Qed.

(** Source for [hsys_AAstar_continuous]: Federer 1.7.9: composition is a
    bounded bilinear map ([hsys_comp_norm]), hence A ↦ A ∘ A^* is
    continuous ([bounded_bilinear_continuous_factors]). *)
Lemma hsys_AAstar_continuous :
  continuous (fun A : HXZ => (hom_comp A (hsys_adjoint A) : HZZ)).
Proof.
have hbil : norm_bounded_bilinear (hom_norm hX hZ heX) (hom_norm hZ hX heZ)
    (hom_norm hZ hZ heZ) (fun (A : Hom X Z) (C : Hom Z X) => hom_comp A C).
  split; last first.
    exists 1; split; first exact: ler01.
    by move=> A C; rewrite mul1r; exact: hsys_comp_norm.
  split=> [C|A]; first exact: hom_precompose_linear.
  exact: hom_postcompose_linear.
have hid : continuous (fun A : HXZ => (A : HXZ)).
  apply: (metric_fixed_lipschitz_continuous ler01) => A B.
  by rewrite mul1r.
have hc := @bounded_bilinear_continuous_factors R _ _ _ _ _ _
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))
  (inner_norm_real_norm (hom_inner_productP hZ hX heZ))
  (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)) _ hbil HXZ
  (fun A => A) (@hsys_adjoint R n) hid hsys_adjoint_continuous.
exact: hc.
Qed.

(** Source for [hsys_J_wedge]: Kolasiński (2026), 2.1:
    J(A) = ⋆(A e_1 ∧ ⋯ ∧ A e_n), with A e_1 ∧ ⋯ ∧ A e_n
    = (⋀_n A)(e_1 ∧ ⋯ ∧ e_n) (Federer 1.4.1). *)
Definition hsys_J_linear (xi : exterior_power Z n) : Z :=
  @exterior_first_inverse _ Z (exterior_reindex (subSnn n)
    (hodge_vector h2 hZ (hsys_top_vector R n) (leqnSn n) xi)).

(** Source for [hsys_J_wedge]: Kolasiński (2026), 2.1, the definition
    of J(A), written with [euclidean_differential_top_word]
    A e_1 ∧ ⋯ ∧ A e_n of Federer 3.2.25. *)
Lemma hsys_J_wedge (A : Hom X Z) :
  hsys_J A = hsys_J_linear (euclidean_differential_top_word A).
Proof.
rewrite /hsys_J /hsys_J_linear /hsys_source_top_vector.
by rewrite exterior_power_map_e_lambda.
Qed.

(** Source for [hsys_exterior_reindexB]: the identification of
    ⋀_p V with ⋀_q V for p = q is linear (Federer 1.3.1). *)
Lemma hsys_exterior_reindexB (V : lmodType R) (p q : nat) (h : p = q)
    (x y : exterior_power V p) :
  exterior_reindex h (x - y) = exterior_reindex h x - exterior_reindex h y.
Proof. by case: q / h. Qed.

(** Source for [hsys_J_linear_isometry]: Federer 1.7.8 and 1.3.1: the
    map ⋀_n R^{n+1} → R^{n+1} in the definition of J is a linear isometry
    ([hodge_vector_norm], [hsys_first_inverse_norm]). *)
Lemma hsys_J_linear_dist (xi eta : exterior_power Z n) :
  NZ (hsys_J_linear xi - hsys_J_linear eta) = exterior_norm h2 hZ (xi - eta).
Proof.
rewrite /hsys_J_linear -linearB -hsys_exterior_reindexB -linearB.
rewrite hsys_first_inverse_norm hsys_exterior_norm_reindex.
exact: (hodge_vector_norm heZ (@hsys_top_vector_norm R n) (leqnSn n)).
Qed.

(** Source for [hsys_J_continuous]: Kolasiński (2026), 3.4: A ↦ J(A) is
    continuous on Hom(R^n, R^{n+1}). The exterior product
    A e_1 ∧ ⋯ ∧ A e_n depends continuously on A in the operator norm
    (Federer 1.8.1, [euclidean_differential_top_word_continuous]),
    ‖A‖ <= |A| (1.7.9), and the remaining map is a linear isometry. *)
Lemma hsys_J_continuous : continuous (fun A : HXZ => (hsys_J A : TZ)).
Proof.
have hid : continuous (fun A : HXZ => (A : HOP)).
  apply: (metric_fixed_lipschitz_continuous ler01) => A B.
  rewrite !real_norm_metric_distanceE mul1r.
  have := euclidean_operator_le_hilbert_norm (A - B).
  by rewrite euclidean_hilbert_hom_normE.
have hw := @euclidean_differential_top_word_continuous R n n.+1.
have hL : continuous (fun xi : inner_metric_space
    (@exterior_inner_productP R h2 Z dotZ hZ n) => (hsys_J_linear xi : TZ)).
  apply: (metric_fixed_lipschitz_continuous ler01) => xi eta.
  by rewrite !inner_metric_distanceE mul1r hsys_J_linear_dist.
have -> : (fun A : HXZ => (hsys_J A : TZ)) =
    (fun A => hsys_J_linear (euclidean_differential_top_word (A : HOP))).
  by apply: funext => A; exact: hsys_J_wedge.
move=> A; exact: continuous_comp (hid A) (continuous_comp (hw A) (hL _)).
Qed.

End MapContinuity.
