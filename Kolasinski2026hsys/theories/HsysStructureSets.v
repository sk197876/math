(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure): the set P and 3.10(3)
    (eq:structure:P), the set A = P ∖ N, and the maps

      Q(x) = |Du(x)|^{n-2} Du(x) ∘ Du(x)^* / |J u(x)|
           = |Du(x)|^n / |J u(x)| Y(Du(x))      for x ∈ A,

    with the bound |Q(x)| |J u(x)| <= |Du(x)|^n, together with the
    measurability of the functions involved. N is the complement of
    ⋃_i F_i for the closed sets F_i of Hajłasz (2000), Theorem 12,
    p. 237. Sources: Kolasiński (2026), 2.1, 2.5(1), 3.10; Federer 2.2.1,
    p. 59, 2.3.2, p. 73. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From mathcomp.analysis.normedtype_theory Require Import num_normedtype
  normed_module.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP InnerProductLaws
  HilbertFormCompactness InnerMetric HomInner EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasurableTotalBasic MeasureStepIntegralIdentification
  SummableRealFunctionUP BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic BVCurveMeasurable RealReciprocalBorel
  RealTotalMeasurabilityProjection MeasurableRealEmbedding
  MeasurableGraphEquivalence CharacteristicFunctionUP CharacteristicBorel
  BorelFiniteRealProduct LinearBasis FiniteDualDimension NormDifferentialUP
  NormFiniteLinearBound ContinuousRealFunctional NormMetricJointScale
  TopologicalProductMaps.
From DPGPR Require Import DgprMainMeasure.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysHadamard HsysWeakSolution HsysMapContinuity HsysPushSetting
  HsysPushBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section StructureDefinitions.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation NZ := (inner_norm hZ).

(** Source for [hsys_structure_P]: Kolasiński (2026), proof of 3.10,
    first sentence: P is the set of x ∈ U(0, ρ) with |u(x)| > R_0,
    Du(x) ≠ 0 and |Du(x)|^n <= κ |J u(x)|. *)
Definition hsys_structure_P (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) : set X :=
  [set x | [/\ hsys_ball 0 rho x, R0 < NZ (u x), Du x != 0 &
    hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)]].

(** Source for [hsys_structure_weight]: Kolasiński (2026), proof of
    3.10, the terms |Du(x)|^n / |J u(x)| of the sum defining θ_0. *)
Definition hsys_structure_weight (Du : X -> Hom X Z) (x : X) : R :=
  hsys_hom_norm (Du x) ^+ n / NZ (hsys_map_J Du x).

(** Source for [hsys_structure_Q]: Kolasiński (2026), proof of 3.10,
    Q(x) = |Du(x)|^{n-2} Du(x) ∘ Du(x)^* / |J u(x)|. *)
Definition hsys_structure_Q (Du : X -> Hom X Z) (x : X) : Hom Z Z :=
  (NZ (hsys_map_J Du x))^-1 *:
    (hsys_hom_norm (Du x) ^+ (n - 2) *: hom_comp (Du x) (hsys_adjoint (Du x))).

(** Source for [hsys_structure_A]: Kolasiński (2026), proof of 3.10,
    A = P ∖ N, where N = R^n ∖ ⋃_i F_i is the L^n null set of Hajłasz
    (2000), Theorem 12, p. 237, and the F_i are the closed sets on which
    the extension f of u is Lipschitzian. *)
Definition hsys_structure_A (u : X -> Z) (Du : X -> Hom X Z)
    (R0 kappa rho : R) (F : nat -> set X) : set X :=
  hsys_structure_P u Du R0 kappa rho `&` \bigcup_i F i.

(** Source for [hsys_structure_cut]: Kolasiński (2026), proof of 3.10:
    "the functions g that equal ψ on A and 0 elsewhere". *)
Definition hsys_structure_cut (A : set X) (psi : X -> R) (x : X) : R :=
  if x \in A then psi x else 0.

End StructureDefinitions.

Section StructureSets.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation NZZ := (hom_norm hZ hZ heZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation HZZ := (real_norm_metric_space hNZZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation RL := (real_line_metric R).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).
Hypothesis hrho : 0 < rho < 1.
Hypothesis hdist : measure_almost_everywhere_on Leb
  (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
  [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)].

Local Notation P := (hsys_structure_P u Du R0 kappa rho).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation Q := (hsys_structure_Q Du).
Local Notation w := (hsys_structure_weight Du).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.

(** Source for [hsys_borel_setI]: Federer 2.1.2, p. 54, and 2.2.1, p. 59:
    the Borel sets form a Borel family, closed under intersections. *)
Lemma hsys_borel_setI (A B : set T) :
  borel_set A -> borel_set B -> borel_set (A `&` B).
Proof.
move=> hA hB; rewrite -[B]setCK -setDE.
exact: borel_set_difference hA (borel_set_complement hB).
Qed.
Let hLr : is_borel_regular_measure Leb := euclidean_lebesgue_borel_regular R n.

(** Source for [hsys_structure_P_jacobian]: Kolasiński (2026), proof of
    3.10: "Then ⋀_n Du(x) ≠ 0 for x ∈ P", in the form |J u(x)| > 0
    (2.1: |J(A)| = |⋀_n A|): 0 < |Du(x)|^n <= κ |J u(x)|. *)
Lemma hsys_structure_P_jacobian x : P x -> 0 < Ju x.
Proof.
move=> [_ _ hD hk].
have hpos : 0 < hsys_hom_norm (Du x) ^+ n.
  by rewrite exprn_gt0 // inner_norm_gt0.
rewrite lt_neqAle inner_norm_nonnegative andbT; apply/eqP => h0.
by move: (lt_le_trans hpos hk); rewrite -h0 mulr0 ltxx.
Qed.

(** Source for [hsys_structure_P_ae]: Kolasiński (2026), 3.10(3)
    (eq:structure:P): Du(x) = 0 or x ∈ P for L^n almost all
    x ∈ U(0, ρ) with |u(x)| > R_0, by 3.10(1) and U(0, ρ) ⊆ U. *)
Lemma hsys_structure_P_ae :
  measure_almost_everywhere_on Leb (hsys_ball 0 rho `&` [set x | R0 < NZ (u x)])
    [set x | Du x = 0 \/ P x].
Proof.
apply: (measure_null_subset hLm _ hdist) => x [[hx hux] hn].
have hx1 : hsys_ball 0 1 x by apply: lt_trans hx _; case/andP: hrho.
split; first by split.
move=> hk; apply: hn; case: (eqVneq (Du x) 0) => hD; first by left.
by right; split.
Qed.

(** Source for [hsys_norm_TZ_continuous]: the Euclidean norm of R^{n+1}
    is continuous (Federer 2.3.8, p. 78; the inner and the norm topology
    agree, [euclidean_distribution_inner_to_norm]). *)
Lemma hsys_norm_TZ_continuous : continuous (fun y : TZ => (NZ y : RL)).
Proof.
move=> y; exact: continuous_comp
  (@euclidean_distribution_inner_to_norm R n.+1 y)
  (@real_norm_metric_norm_continuous R _ _ hNZ y).
Qed.

(** Source for [hsys_jacobian_continuous]: A ↦ |J(A)| is continuous on
    Hom(R^n, R^{n+1}) ([hsys_J_continuous]). *)
Lemma hsys_jacobian_continuous :
  continuous (fun A : HXZ => (NZ (hsys_J A) : RL)).
Proof.
move=> A; exact: continuous_comp (@hsys_J_continuous R n A)
  (@hsys_norm_TZ_continuous (hsys_J A)).
Qed.

(** Source for [hsys_jacobian_borel]: x ↦ |J u(x)| is a Borel function,
    since Du is a Borel map (Kolasiński (2026), 3.1; Federer 2.3.2). *)
Lemma hsys_jacobian_borel : is_borel_function (fun x : T => (Ju x : RL)).
Proof.
exact: borel_function_composition hDu
  (continuous_borel_function hsys_jacobian_continuous).
Qed.

(** Source for [hsys_norm_power_borel]: x ↦ |Du(x)|^k is a Borel
    function. *)
Lemma hsys_norm_power_borel k :
  is_borel_function (fun x : T => (hsys_hom_norm (Du x) ^+ k : RL)).
Proof.
exact: borel_function_composition hDu
  (continuous_borel_function (@hsys_hom_norm_power_continuous R n k)).
Qed.

(** Source for [hsys_structure_P_borel]: P is a Borel set, as an
    intersection of preimages of open and closed sets under the Borel
    maps u, |Du|^n and |J u| (Federer 2.2.1, p. 59). *)
Lemma hsys_structure_P_borel : borel_set (P : set T).
Proof.
have hb1 : borel_set (hsys_ball 0 rho : set T) := hsys_ball_borel n rho.
have hb2 : borel_set [set x : T | R0 < NZ (u x)].
  have hc : is_borel_function (fun x : T => (NZ (u x) : RL)).
    exact: borel_function_composition hu
      (continuous_borel_function hsys_norm_TZ_continuous).
  exact: hc _ (@open_gt R R0).
have hb3 : borel_set [set x : T | Du x != 0].
  have he : [set x : T | Du x != 0] =
      [set x : T | 0 < (hsys_hom_norm (Du x) ^+ 1 : RL)].
    by apply/seteqP; split => x /=; rewrite expr1 inner_norm_gt0.
  rewrite he; exact: hsys_norm_power_borel _ _ (@open_gt R 0).
have hb4 : borel_set [set x : T |
    hsys_hom_norm (Du x) ^+ n <= kappa * Ju x].
  have hc : is_borel_function (fun x : T =>
      (kappa * Ju x - hsys_hom_norm (Du x) ^+ n : RL)).
    have hcont : continuous (fun A : HXZ =>
        (kappa * NZ (hsys_J A) - hsys_hom_norm A ^+ n : R^o)).
      move=> A.
      have hk :
          {for A, continuous (fun B : HXZ => (kappa * NZ (hsys_J B) : R^o))}.
        apply: (@continuousM R HXZ (fun _ => kappa)); last first.
          exact: hsys_jacobian_continuous.
        exact: (@cst_continuous HXZ R^o kappa A).
      exact: (@continuousB R R^o HXZ _ _ A hk
        (@hsys_hom_norm_power_continuous R n n A)).
    exact: borel_function_composition hDu (continuous_borel_function hcont).
  have he : [set x : T | hsys_hom_norm (Du x) ^+ n <= kappa * Ju x] =
      (fun x : T => (kappa * Ju x - hsys_hom_norm (Du x) ^+ n : RL))
        @^-1` [set t | 0 <= t].
    by apply/seteqP; split => x /=; rewrite subr_ge0.
  rewrite he; exact: borel_function_preimage hc _
    (closed_borel_set (@closed_ge R 0)).
have -> : (P : set T) = hsys_ball 0 rho `&` [set x : T | R0 < NZ (u x)] `&`
    [set x : T | Du x != 0] `&`
    [set x : T | hsys_hom_norm (Du x) ^+ n <= kappa * Ju x].
  by apply/seteqP; split => x; [case=> *|case=> [[[]]]].
have h12 := hsys_borel_setI hb1 hb2.
have h123 := hsys_borel_setI h12 hb3.
exact: hsys_borel_setI h123 hb4.
Qed.

Variable F : nat -> set X.
Local Notation A := (hsys_structure_A u Du R0 kappa rho F).

(** Source for [hsys_structure_A_P]: A = P ∖ N ⊆ P. *)
Lemma hsys_structure_A_P : A `<=` P.
Proof. by move=> x []. Qed.

(** Source for [hsys_structure_A_borel]: A = P ∩ ⋃_i F_i is a Borel set,
    since P is Borel and the F_i are closed (Federer 2.2.1, p. 59). *)
Lemma hsys_structure_A_borel :
  (forall i, closed (F i : set T)) -> borel_set (A : set T).
Proof.
move=> hF; apply: hsys_borel_setI hsys_structure_P_borel _.
apply: (borel_set_countable_union (countableP setT)) => i _.
exact: closed_borel_set (hF i).
Qed.

(** Source for [hsys_structure_PA_null]: Kolasiński (2026), proof of
    3.10: "Since L^n(P ∖ A) = 0", because P ∖ A ⊆ N. *)
Lemma hsys_structure_PA_null :
  Leb (~` \bigcup_i F i) = 0 -> Leb (P `\` A) = 0.
Proof.
move=> hN; apply: (measure_null_subset hLm _ hN) => x [hP hA] hF.
exact: hA (conj hP hF).
Qed.

(** Source for [hsys_structure_weight_ge]: Kolasiński (2026), proof of
    3.10: "By 2.5(1), each term of the sum defining θ_0(y) is at least
    n^{n/2}", since n^{n/2} |J u(x)| <= |Du(x)|^n and |J u(x)| > 0 for
    x ∈ P. *)
Lemma hsys_structure_weight_ge x : P x -> Num.sqrt n%:R ^+ n <= w x.
Proof.
move=> hx; rewrite /hsys_structure_weight ler_pdivlMr.
  exact: hsys_hadamard_amgm.
exact: hsys_structure_P_jacobian.
Qed.

(** Source for [hsys_structure_norm_split]: |A|^n = |A|^{n-2} |A|^2 for
    n >= 2. *)
Lemma hsys_structure_norm_split (B : Hom X Z) : (2 <= n)%N ->
  hsys_hom_norm B ^+ n = hsys_hom_norm B ^+ (n - 2) * hsys_hom_norm B ^+ 2.
Proof. by move=> hn; rewrite -exprD subnK. Qed.

(** Source for [hsys_structure_Q_bound]: Kolasiński (2026), proof of
    3.10: "Since |A ∘ A^*| <= |A|^2 for linear maps A, we have
    |Q(x)| |J u(x)| <= |Du(x)|^n"; the inequality holds for every x,
    since Q(x) = 0 if J u(x) = 0. *)
Lemma hsys_structure_Q_bound x : (2 <= n)%N ->
  NZZ (Q x) * Ju x <= hsys_hom_norm (Du x) ^+ n.
Proof.
move=> hn; have hD0 : 0 <= hsys_hom_norm (Du x) := inner_norm_nonnegative _ _.
have hJ0 : 0 <= Ju x := inner_norm_nonnegative _ _.
case: (eqVneq (Ju x) 0) => hJ; first by rewrite hJ mulr0 exprn_ge0.
rewrite /hsys_structure_Q /hom_norm !inner_normZ.
rewrite ger0_norm ?invr_ge0 // ger0_norm ?exprn_ge0 //.
rewrite mulrAC mulVf // mul1r (hsys_structure_norm_split _ hn).
have hA := hsys_AAstar_norm (Du x).
by rewrite ler_wpM2l // exprn_ge0.
Qed.

(** Source for [hsys_structure_Q_Y]: Kolasiński (2026), proof of 3.10,
    Q(x) = |Du(x)|^n / |J u(x)| Y(Du(x)) for x ∈ A (here for x ∈ P),
    with Y(A) = |A|^{-2} A ∘ A^* of 2.1. *)
Lemma hsys_structure_Q_Y x : (2 <= n)%N -> P x -> Q x = w x *: hsys_Y (Du x).
Proof.
move=> hn hx; have [_ _ hD _] := hx.
have hb : hsys_hom_norm (Du x) ^+ 2 != 0.
  by rewrite gt_eqF // exprn_gt0 // inner_norm_gt0.
rewrite /hsys_structure_Q /hsys_structure_weight /hsys_Y !scalerA.
congr (_ *: _); rewrite (hsys_structure_norm_split _ hn).
by rewrite [RHS]mulrAC mulfK // mulrC.
Qed.

(** Source for [hsys_structure_Q_jacobian]: Kolasiński (2026), proof of
    3.10: |J u(x)| Q(x) = |Du(x)|^{n-2} Du(x) ∘ Du(x)^* for x ∈ P. *)
Lemma hsys_structure_Q_jacobian x : P x ->
  Ju x *: Q x =
    hsys_hom_norm (Du x) ^+ (n - 2) *: hom_comp (Du x) (hsys_adjoint (Du x)).
Proof.
move=> hx; have hJ := hsys_structure_P_jacobian hx.
by rewrite /hsys_structure_Q scalerA mulfV ?scale1r // gt_eqF.
Qed.

(** Source for [hsys_real_borel_measurable]: Federer 2.3.2(4), p. 73, and
    2.2.3, p. 61: a real Borel function on R^n is μ measurable for a Borel
    regular measure μ. *)
Lemma hsys_real_borel_measurable (mu : set T -> \bar R) (f : T -> R) :
  is_measure mu -> is_borel_regular_measure mu ->
  is_borel_function (f : T -> RL) ->
  is_measure_measurable_function mu (real_total_integrand f).
Proof.
move=> hm hr hf.
have h := measurable_total_real_embedding hm
  (borel_map_measure_measurable hm hr hf).
apply: (measurable_function_graph_equivalent _ h) => x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [hsys_structure_cut_borel]: Federer 2.2.14, p. 70: the
    function equal to a Borel function f on a Borel set B and to 0
    elsewhere is the product of f with the characteristic function of B,
    hence Borel. *)
Lemma hsys_structure_cut_borel (B : set X) (f : X -> R) :
  borel_set (B : set T) -> is_borel_function (f : T -> RL) ->
  is_borel_function (hsys_structure_cut B f : T -> RL).
Proof.
move=> hB hf.
pose chi := fun x : T => (if x \in B then 1 else 0 : RL).
have hchi : is_characteristic_function (B : set T) chi.
  by split=> x hx; rewrite /chi ?(mem_set hx) ?memNset.
have hp := borel_finite_real_product hf
  ((@characteristic_function_borel_iff R T B chi hchi).1 hB).
have -> : (hsys_structure_cut B f : T -> RL) = fun x : T => (f x * chi x : RL).
  by apply: funext => x; rewrite /hsys_structure_cut /chi; case: ifP;
    rewrite ?mulr1 ?mulr0.
exact: hp.
Qed.

(** Source for [hsys_jacobian_inv_borel]: x ↦ |J u(x)|^{-1} is a Borel
    function, the reciprocal being a Borel function of the real
    variable. *)
Lemma hsys_jacobian_inv_borel :
  is_borel_function (fun x : T => ((Ju x)^-1 : RL)).
Proof.
have h := borel_function_composition hsys_jacobian_borel
  (@real_reciprocal_borel R).
exact: h.
Qed.

(** Source for [hsys_structure_weight_borel]: the function
    x ↦ |Du(x)|^n |J u(x)|^{-1} is Borel (Federer 2.2.14, p. 70; the
    reciprocal is a Borel function of the real variable). *)
Lemma hsys_structure_weight_borel : is_borel_function (w : T -> RL).
Proof.
have -> : (w : T -> RL) =
  fun x : T => (hsys_hom_norm (Du x) ^+ n * (Ju x)^-1 : RL) by [].
apply: borel_finite_real_product (hsys_norm_power_borel n) _.
exact: hsys_jacobian_inv_borel.
Qed.

(** Source for [hsys_structure_B_borel]: the map
    x ↦ |Du(x)|^{n-2} Du(x) ∘ Du(x)^* of 3.3 is a Borel map into
    Hom(R^{n+1}, R^{n+1}). *)
Lemma hsys_structure_B_borel : is_borel_function (fun x : T =>
  (hsys_hom_norm (Du x) ^+ (n - 2) *: hom_comp (Du x) (hsys_adjoint (Du x))
    : HZZ)).
Proof.
have hQ : continuous (fun B : HXZ => (hsys_hom_norm B ^+ (n - 2) *:
    hom_comp B (hsys_adjoint B) : HZZ)).
  have hp := topological_pair_continuous
    (@hsys_hom_norm_power_continuous R n (n - 2)) (@hsys_AAstar_continuous R n).
  move=> B; exact: continuous_comp (hp B)
    (@real_norm_metric_joint_scale_continuous R _ _ hNZZ _).
exact: borel_function_composition hDu (continuous_borel_function hQ).
Qed.

Variables (d : nat) (b : 'I_d -> Hom Z Z) (hb : is_basis b).

(** Source for [hsys_coordinate_bound]: Federer 1.1.4, p. 11, and 2.3.8:
    each coordinate functional with respect to a basis of the finite
    dimensional space Hom(R^{n+1}, R^{n+1}) is bounded. *)
Lemma hsys_coordinate_bound i :
  exists C : R, 0 <= C /\ forall B, `|dual_basis hb i B| <= C * NZZ B.
Proof.
have [C [hC hB]] := @norm_finite_linear_bounded R _ R^o _ (fun t : R => `|t|)
  hNZZ (scalar_absolute_value_norm R) d b hb (dual_basis hb i).
by exists C.
Qed.

(** Source for [hsys_coordinate_continuous]: a bounded linear functional
    is continuous (Federer 2.3.8, p. 78). *)
Lemma hsys_coordinate_continuous i :
  continuous (fun B : HZZ => (dual_basis hb i B : RL)).
Proof.
have [C [hC hB]] := hsys_coordinate_bound i.
exact: (bounded_real_functional_continuous
  (a := hom_as_linear (dual_basis hb i))
  hC hB).
Qed.

(** Source for [hsys_structure_Q_coordinate_borel]: Kolasiński (2026),
    proof of 3.10, "the coordinates of Q with respect to a basis of
    Hom(R^{n+1}, R^{n+1})" are Borel functions. *)
Lemma hsys_structure_Q_coordinate_borel i :
  is_borel_function (fun x : T => (dual_basis hb i (Q x) : RL)).
Proof.
have -> : (fun x : T => (dual_basis hb i (Q x) : RL)) = fun x : T =>
    ((Ju x)^-1 * dual_basis hb i (hsys_hom_norm (Du x) ^+ (n - 2) *:
      hom_comp (Du x) (hsys_adjoint (Du x))) : RL).
  by apply: funext => x; rewrite /hsys_structure_Q linearZ.
apply: borel_finite_real_product; first exact: hsys_jacobian_inv_borel.
have h := borel_function_composition hsys_structure_B_borel
  (continuous_borel_function (@hsys_coordinate_continuous i)).
exact: h.
Qed.

(** Source for [hsys_structure_Q_coordinate_bound]: Kolasiński (2026),
    proof of 3.10: by |Q(x)| |J u(x)| <= |Du(x)|^n, the coordinates of Q
    satisfy |Q_i(x)| |J u(x)| <= C |Du(x)|^n. *)
Lemma hsys_structure_Q_coordinate_bound i : (2 <= n)%N ->
  exists C : R, 0 <= C /\ forall x,
    `|dual_basis hb i (Q x)| * Ju x <= C * hsys_hom_norm (Du x) ^+ n.
Proof.
move=> hn; have [C [hC hB]] := hsys_coordinate_bound i.
exists C; split=> // x.
have hJ0 : 0 <= Ju x := inner_norm_nonnegative _ _.
apply: le_trans (ler_wpM2r hJ0 (hB (Q x))) _.
by rewrite -mulrA ler_wpM2l // hsys_structure_Q_bound.
Qed.

End StructureSets.
