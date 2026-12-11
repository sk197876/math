(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure), display (eq:structure:A):

      μ_ρ(E) = ∫_{A ∩ u^{-1}[E]} |Du|^n dL^n,
      Σ_ρ(F) = ∫_A |J u(x)| F(u(x)) • Q(x) dL^n x,

    for Borel sets E ⊆ R^{n+1} ∖ B(0, R_0) and F ∈ K(R^{n+1},
    Hom(R^{n+1}, R^{n+1})) vanishing on B(0, R_0). They follow from
    3.4(1) (eq:stress:borel), 3.4(2), 3.10(3) (eq:structure:P) and
    L^n(P ∖ A) = 0. The integrals over A are written as integrals over
    R^n of the functions vanishing off A (Federer 2.4.10, p. 85). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP InnerMetric HomInner EuclideanHomInnerCharts
  HilbertFormCompactness EuclideanLebesgueDimensions PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureSubsetIntegral
  RestrictedIntegralIdentity SummableRealFunctionUP BorelRegularMeasureUP
  TopologicalBorel.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution HsysCompactMaps
  HsysPushSetting HsysPushMeasure HsysPushBounds.
From Kolasinski2026 Require Import HsysStructureSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AlmostTransfer.
Variables (R : realType) (S : choiceType).

(** Source for [hsys_integral_almost_transfer]: Federer 2.4.4(6), p. 82,
    and 2.3.2: an integral is unchanged if the integrand is altered on a
    μ null set N; here the new integrand is a real function g which agrees
    with f off N. *)
Lemma hsys_integral_almost_transfer (mu : set S -> \bar R)
    (f : partial_function S (\bar R)) (g : S -> R) (N : set S) a :
  is_measure mu -> is_measure_integral mu f a -> mu N = 0%E ->
  (forall x, ~ N x -> partial_function_graph f x (g x)%:E) ->
  is_measure_integral mu (real_total_integrand g) a.
Proof.
move=> hm hf hN hg; apply: (measure_integral_almost_equal hm hf).
apply: (measure_null_subset hm _ hN) => x hx; apply: contrapT => hNx.
apply: hx; exists (g x)%:E; split; first exact: hg.
exact/real_total_integrand_graph.
Qed.

End AlmostTransfer.

Section StructureReduce.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heZ := (@coordinate_basisP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation hNZ := (inner_norm_real_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation NTZ := (real_norm_metric_space hNZ).
Local Notation hNZZ := (inner_norm_real_norm (hom_inner_productP hZ hZ heZ)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation KH := (@hsys_compact_maps R n.+1 _ _ hNZZ).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 n.+1).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Variable F : nat -> set X.
Hypothesis hP : hsys_push_hypotheses u Du rho.
Hypothesis hn : (2 <= n)%N.
Hypothesis hrho : 0 < rho < 1.
Hypothesis hdist : measure_almost_everywhere_on Leb
  (hsys_ball 0 1 `&` [set x | R0 < NZ (u x)])
  [set x | hsys_hom_norm (Du x) ^+ n <= kappa * NZ (hsys_map_J Du x)].
Hypothesis hFN : Leb (~` \bigcup_i F i) = 0%E.

Local Notation P := (hsys_structure_P u Du R0 kappa rho).
Local Notation A := (hsys_structure_A u Du R0 kappa rho F).
Local Notation Q := (hsys_structure_Q Du).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation mu := (hsys_mu_measure hP).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hbH := inner_bilinear (@euclidean_hom_inner_productP R n.+1 n.+1).

(** Source for [hsys_structure_exceptional]: the L^n null set off which
    3.10(3) (eq:structure:P) holds and A = P. *)
Definition hsys_structure_exceptional : set X :=
  ((hsys_ball 0 rho `&` [set x | R0 < NZ (u x)]) `\`
    [set x | Du x = 0 \/ P x]) `|` (P `\` A).

Local Notation N0 := hsys_structure_exceptional.

(** Source for [hsys_structure_exceptional_null]: Kolasiński (2026), proof
    of 3.10, 3.10(3) (eq:structure:P) and "L^n(P ∖ A) = 0". *)
Lemma hsys_structure_exceptional_null : Leb N0 = 0%E.
Proof.
have h1 := hsys_structure_P_ae hrho hdist.
have h2 := hsys_structure_PA_null u Du R0 kappa rho hFN.
rewrite /measure_almost_everywhere_on in h1.
have h3 := measure_null_union hLm h1 h2.
rewrite /hsys_structure_exceptional; exact: h3.
Qed.

(** Source for [hsys_structure_exceptional_Du]: Kolasiński (2026), proof of
    3.10: off the exceptional null set, Du(x) = 0 whenever x ∈ U(0, ρ),
    |u(x)| > R_0 and x ∉ A. *)
Lemma hsys_structure_exceptional_Du x : ~ N0 x -> hsys_ball 0 rho x ->
  R0 < NZ (u x) -> ~ A x -> Du x = 0.
Proof.
move=> hN hx hux hA.
have hD : Du x = 0 \/ P x.
  by apply: contrapT => hD; apply: hN; left; split.
case: hD => // hPx; exfalso; apply: hN; right; by split.
Qed.

(** Source for [hsys_structure_norm_power_zero]: |0|^n = 0 for n >= 1. *)
Lemma hsys_structure_norm_power_zero x : Du x = 0 ->
  hsys_hom_norm (Du x) ^+ n = 0.
Proof.
move=> hD; rewrite hD /hsys_hom_norm inner_norm0 expr0n.
by move: hn; case: n.
Qed.

(** Source for [hsys_structure_A_mu]: Kolasiński (2026), proof of 3.10,
    first equation of (eq:structure:A):
    μ_ρ(E) = ∫_{A ∩ u^{-1}[E]} |Du|^n dL^n, from 3.4(1)
    (eq:stress:borel), 3.10(3) and L^n(P ∖ A) = 0. *)
Theorem hsys_structure_A_mu (E : set NTZ) :
  borel_set E -> E `<=` [set y | R0 < NZ y] ->
  is_measure_integral Leb
    (real_total_integrand (hsys_structure_cut (A `&` ((u : T -> NTZ) @^-1` E))
      (fun x => hsys_hom_norm (Du x) ^+ n)))
    (mu E).
Proof.
move=> hE hER.
have h1 := hsys_3_4_1 hP hE.
have hb : measure_measurable Leb (hsys_ball 0 rho : set T).
  exact: borel_regular_borel_measurable hLm
    (euclidean_lebesgue_borel_regular R n) _ (hsys_ball_borel n rho).
have h2 := (@restricted_integral_zero_extension_iff R _ Leb hLm _ _ _ hb).1 h1.
apply: (hsys_integral_almost_transfer hLm h2
  hsys_structure_exceptional_null) => x hN.
rewrite /hsys_structure_cut.
case: (pselect (hsys_ball 0 rho x)) => hx; last first.
  rewrite partial_function_zero_extension_off // memNset //.
  by case=> -[[]].
rewrite partial_function_zero_extension_on //.
case: (pselect (E (u x))) => hux; last first.
  rewrite partial_function_zero_extension_off // memNset //.
  by case.
rewrite partial_function_zero_extension_on // real_total_integrand_graph.
case: (pselect (A x)) => hA; first by rewrite mem_set.
rewrite memNset; last by case.
by rewrite hsys_structure_norm_power_zero // hsys_structure_exceptional_Du
  // hER.
Qed.

(** Source for [hsys_structure_A_Sigma]: Kolasiński (2026), proof of 3.10,
    second equation of (eq:structure:A):
    Σ_ρ(F) = ∫_A |J u(x)| F(u(x)) • Q(x) dL^n x, from 3.4(2),
    "F(u(x)) = 0 whenever |u(x)| <= R_0", 3.10(3) and L^n(P ∖ A) = 0. *)
Theorem hsys_structure_A_Sigma (G : Z -> Hom Z Z) : KH G ->
  (forall y, NZ y <= R0 -> G y = 0) ->
  is_measure_integral Leb
    (real_total_integrand (fun x =>
      hsys_structure_cut A (fun x => dotH (G (u x)) (Q x)) x * Ju x))
    (hsys_Sigma_value u Du rho G)%:E.
Proof.
move=> hG hG0.
have h1 := (hsys_3_4_2_Sigma hP hn hG).1.
have hb : measure_measurable Leb (hsys_ball 0 rho : set T).
  exact: borel_regular_borel_measurable hLm
    (euclidean_lebesgue_borel_regular R n) _ (hsys_ball_borel n rho).
have h2 := (@restricted_integral_zero_extension_iff R _ Leb hLm _ _ _ hb).1 h1.
apply: (hsys_integral_almost_transfer hLm h2
  hsys_structure_exceptional_null) => x hN.
rewrite /hsys_structure_cut.
case: (pselect (hsys_ball 0 rho x)) => hx; last first.
  rewrite partial_function_zero_extension_off // memNset ?mul0r //.
  by case=> -[].
rewrite partial_function_zero_extension_on // real_total_integrand_graph.
case: (pselect (A x)) => hA.
  have hPx : P x by case: hA.
  rewrite mem_set // -(hsys_structure_Q_jacobian hPx) (bilZr hbH).
  by rewrite mulrC.
rewrite memNset // mul0r.
case: (lerP (NZ (u x)) R0) => hux.
  by rewrite hG0 // (bil0l hbH).
rewrite hsys_structure_exceptional_Du //.
have -> : hom_comp (0 : Hom X Z) (hsys_adjoint 0) = 0.
  by apply: hom_ext => v; rewrite hom_compE !hom_zeroE.
by rewrite scaler0 (bil0r hbH).
Qed.

End StructureReduce.
