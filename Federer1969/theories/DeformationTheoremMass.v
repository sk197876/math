(** Federer (1969), 4.2.9, pp. 406-408: the mass estimates (2) and (3)
    of the deformation theorem for eps = 1 and a fixed translation
    vector a in A = [-1, 1]^n.  With m = j + 1, v = (u_m o tau_a)/n and
    w = (u_(m-1) o tau_a)/n, Federer estimates on p. 407
      M(S_i) <= ||T||(|g_(i+1) - g_i| v^-m) <= n^(1/2) ||T||(v^-m)
             <= n^(1/2) n^m ||T||((u_m o tau_a)^-m),
      M[(sigma_m o tau_a)#v T] <= ||T||(v^-m),
    and the same for Q_i, Q_(m-1) and dP = (sigma_(m-1) o tau_a)#w dT
    with w and dT.  The choice of a (4.2.7(2) with the two measures
    ||T|| and ||dT||) gives
      ||T||((u_m o tau_a)^-m) <= 2 C(n, m) M(T),
      ||dT||((u_(m-1) o tau_a)^(1-m)) <= 2 C(n, m - 1) M(dT);
    with C(n, k) <= n^k and n^(1/2) <= n this yields (2) with
    gamma = 2 n^(2m+2).  In case m = 1 the second integral equals
    ||dT||(1) = M(dT) and is used as such; the cruder bound
    2 C(n, 0) M(dT) would give only M(Q) <= 4 M(dT) for n = m = 1,
    whereas gamma = 2.  Federer prints "||dT||(w^-m)" on p. 407, a
    misprint for w^(1-m), since dT has dimension m - 1.  In case m = 0
    (p. 408), M(P) <= ||T||(v^0) = M(T) and
    M(S) <= (n + 1) n^(1/2) M(T) <= 2 n^2 M(T).

    The two integral bounds enter as hypotheses on a; their source is
    4.2.7(2), applied in the assembly of 4.2.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring lra zify.
From Stdlib Require Import Lia.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  NormOpenDomainLaws CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentMassRepresentation
  NormalCurrentsUP FlatCurrentsUP IntegralCurrentInclusions
  CurrentSliceFlatLength MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureIntegralBounds
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSplit
  CharacteristicFunctionUP MeasureCharacteristicIntegral
  SummableRealFunctionUP PartialExtendedOrderLoci
  MeasureUpperIntegralMonotone MeasureUpperIntegralScale
  CubicalSkeleton CubicalRetraction CubicalRetractionSymmetry
  AdmissibleDeformationUP AdmissibleDeformationLimit
  AdmissibleDeformationCurrentFacts AdmissibleDeformationEndpoints
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremDecomposition DeformationTheoremStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [deformation_binomial_le]: supporting lemma for the
    constant gamma = 2 n^(2m+2) of Federer 4.2.9, p. 407: the binomial
    coefficient C(n, k) of 4.2.7(2), p. 404, is at most n^k. *)
Lemma deformation_binomial_le n k : ('C(n, k) <= n ^ k)%N.
Proof.
have h1 : ('C(n, k) <= n ^_ k)%N by rewrite -bin_ffact leq_pmulr ?fact_gt0.
apply: leq_trans h1 _.
elim: k=> [|k ihk]; first by rewrite ffactn0 expn0.
by rewrite ffactnSr expnSr leq_mul ?leq_subr.
Qed.

Section DeformationTheoremMassConstants.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation N := (n%:R : R).

(** Source for [deformation_constant_power]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: x^(2m+2) = x^m x^m x x. *)
Lemma deformation_constant_power (x : R) m :
  x ^+ (2 * m + 2) = x ^+ m * x ^+ m * x * x.
Proof. by rewrite -exprD -!exprSr addn2 mul2n addnn. Qed.

(** Source for [deformation_sqrt_le]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: n^(1/2) <= n for n >= 1; this
    turns the displacement bound n^(1/2) into the factor n of gamma. *)
Lemma deformation_sqrt_le : Num.sqrt N <= N.
Proof.
have h1 : N <= N ^+ 2 by rewrite expr2 ler_peMr ?ler0n ?ler1n.
by apply: le_trans (ler_wsqrtr h1) _; rewrite sqrtr_sqr ger0_norm ?ler0n.
Qed.

(** Source for [deformation_power_mulr]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: x <= 2 n^f y implies
    n^e x <= 2 n^(e+f) y. *)
Lemma deformation_power_mulr e f (x y : R) :
  x <= 2 * N ^+ f * y -> N ^+ e * x <= 2 * N ^+ (e + f) * y.
Proof.
move=> hxy; have -> : 2 * N ^+ (e + f) * y = N ^+ e * (2 * N ^+ f * y).
  by rewrite exprD; ring.
by apply: ler_wpM2l; first by rewrite exprn_ge0 ?ler0n.
Qed.

(** Source for [deformation_power_le]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: 2 n^e y <= 2 n^f y whenever
    e <= f, y >= 0 and n >= 1. *)
Lemma deformation_power_le e f (y : R) : (e <= f)%N -> 0 <= y ->
  2 * N ^+ e * y <= 2 * N ^+ f * y.
Proof.
move=> hef hy; apply: ler_wpM2r=> //; apply: ler_wpM2l; first by rewrite ler0n.
by apply: ler_weXn2l; rewrite ?ler1n.
Qed.

(** Source for [deformation_mass_constants]: supporting lemma for the
    estimates (2) of Federer 4.2.9, p. 407 (their arithmetic for
    m = j + 1 <= n): with t = M(T), b = M(dT),
    c_T >= ||T||((u_m o tau_a)^-m) and c_B >= ||dT||((u_j o tau_a)^-j),
      M(P)  <= n^m c_T + n^m c_B,          M(dP) <= n^j c_B,
      M(Q)  <= (n + 1 - j) n^m c_B,        M(S)  <= (n + 1 - m) n^(m+1) c_T,
    and gamma = 2 n^(2m+2) bounds each right side. *)
Lemma deformation_mass_constants j (t b cT cB : R) : (j < n)%N ->
  0 <= t -> 0 <= b -> 0 <= cT -> cT <= 2 * N ^+ j.+1 * t ->
  cB <= 2 * N ^+ j * b -> (n.+1 - j)%:R * cB <= 2 * N ^+ j.+1 * b ->
  [/\ N ^+ j.+1 * cT + N ^+ j.+1 * cB <=
      2 * N ^+ (2 * j.+1 + 2) * (t + b),
    N ^+ j * cB <= 2 * N ^+ (2 * j.+1 + 2) * b,
    (n.+1 - j)%:R * (N ^+ j.+1 * cB) <= 2 * N ^+ (2 * j.+1 + 2) * b &
    (n.+1 - j.+1)%:R * (N ^+ j.+2 * cT) <= 2 * N ^+ (2 * j.+1 + 2) * t].
Proof.
move=> hjn ht hb hcT0 hcT hcB hcB'.
split.
- rewrite mulrDr; apply: lerD.
    apply: le_trans (deformation_power_mulr j.+1 hcT) _.
    by apply: deformation_power_le=> //; lia.
  apply: le_trans (deformation_power_mulr j.+1 hcB) _.
  by apply: deformation_power_le=> //; lia.
- apply: le_trans (deformation_power_mulr j hcB) _.
  by apply: deformation_power_le=> //; lia.
- rewrite mulrCA; apply: le_trans (deformation_power_mulr j.+1 hcB') _.
  by apply: deformation_power_le=> //; lia.
have hs : (n.+1 - j.+1)%:R <= N by rewrite ler_nat subSS leq_subr.
apply: le_trans (ler_pM _ _ hs (deformation_power_mulr j.+2 hcT)) _.
- exact: ler0n.
- by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
rewrite deformation_constant_power (exprD N j.+2 j.+1) (exprS N j.+1).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [deformation_boundary_bound]: definition supporting the
    estimates (2) of Federer 4.2.9, p. 407: the bound c_B for
    ||dT||((u_j o tau_a)^-j), namely c_B = M(dT) = ||dT||(1) for j = 0
    and c_B = 2 C(n, j) M(dT) (4.2.7(2), p. 404) for j > 0. *)
Definition deformation_boundary_bound j (b : R) : R :=
  if j == 0%N then b else 2 * 'C(n, j)%:R * b.

(** Source for [deformation_boundary_bound_le]: supporting lemma for
    the estimates (2) of Federer 4.2.9, p. 407: c_B <= 2 n^j M(dT) and
    (n + 1 - j) c_B <= 2 n^(j+1) M(dT) for j < n; for j = 0 the second
    bound needs c_B = M(dT) (n + 1 <= 2 n). *)
Lemma deformation_boundary_bound_le j (b : R) : (j < n)%N -> 0 <= b ->
  [/\ 0 <= deformation_boundary_bound j b,
    deformation_boundary_bound j b <= 2 * N ^+ j * b &
    (n.+1 - j)%:R * deformation_boundary_bound j b <= 2 * N ^+ j.+1 * b].
Proof.
rewrite /deformation_boundary_bound; case: j=> [|j] hjn hb /=.
  split=> //; first by rewrite expr0 mulr1; lra.
  rewrite ?subn0 expr1; apply: ler_wpM2r=> //.
  by rewrite -natrM ler_nat; lia.
have hC : 'C(n, j.+1)%:R <= N ^+ j.+1.
  by rewrite -natrX ler_nat deformation_binomial_le.
have hCb : 2 * 'C(n, j.+1)%:R * b <= 2 * N ^+ j.+1 * b.
  by apply: ler_wpM2r=> //; apply: ler_wpM2l; rewrite ?ler0n.
have hCb0 : 0 <= 2 * 'C(n, j.+1)%:R * b by rewrite !mulr_ge0 ?ler0n.
split=> //.
have hs : (n.+1 - j.+1)%:R <= N by rewrite ler_nat subSS leq_subr.
apply: le_trans (ler_pM (ler0n _ _) hCb0 hs hCb) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite (exprS N j.+1); ring.
Qed.

(** Source for [deformation_mass_constants_zero]: supporting lemma for
    the estimate (3) of Federer 4.2.9, p. 408, for M(S) in case m = 0:
    (n + 1) n M(T) <= 2 n^2 M(T). *)
Lemma deformation_mass_constants_zero (t : R) : 0 <= t ->
  (n.+1 - 0)%:R * (N ^+ 1 * t) <= 2 * N ^+ (2 * 0 + 2) * t.
Proof.
move=> ht; rewrite subn0 expr1 muln0 add0n.
have hs : n.+1%:R <= 2 * N by rewrite -natrM ler_nat; lia.
have h0 : 0 <= N * t by rewrite mulr_ge0 ?ler0n.
apply: le_trans (ler_wpM2r h0 hs) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite expr2; ring.
Qed.
End DeformationTheoremMassConstants.

Section DeformationTheoremMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation g := (@deformation_map R n).
Local Notation hv k a := (@deformation_weight_admissible R n k a).
Local Notation mu p T hR := (@NormalisedCurrent.measure R h2 n p Full hFull T
  hR).
Local Notation gamma := (@deformation_theorem_constant R n).
Implicit Types (a x : X) (i j k p : nat).

(** Source for [deformation_weight_integral_zero]: ||P||(w^0) =
    ||P||(R^n) = M(P) for every weight w (M(P) = ||P||(R^n), Federer
    4.1.7, p. 358, and the integral of a characteristic function,
    2.4.5, p. 83); used for ||dT||(w^(1-m)) = M(dT) when m = 1 and
    ||T||(v^0) = M(T) when m = 0 in 4.2.9, pp. 407-408. *)
Lemma deformation_weight_integral_zero (w : X -> R) p (P : C p)
    (hR : rep p P) :
  admissible_weight_integral w hR 0 = M p P.
Proof.
have hm : is_measure (mu p P hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull P hR)).
have hchar : is_characteristic_function [set: UT] (fun _ : UT => (1 : R)).
  by constructor=> [x _ //|x hx]; exfalso; exact: hx I.
have hi := measure_characteristic_integral hm hchar
  (measure_measurable_whole hm).
rewrite (current_represented_mass_total hR) /admissible_weight_integral.
have -> : (fun z : UT => admissible_weight_power w 0 (set_val z)) =
    (fun _ : UT => (1 : R)).
  by apply: funext=> z; rewrite /admissible_weight_power expr0.
exact: measure_upper_integral_unique (measure_upper_integral_specification _ _)
  hi.2.1.
Qed.

(** Source for [deformation_mass_sum]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: M(sum_i F_i) <= sum_i M(F_i)
    for finitely many currents, by the triangle inequality for the mass
    (4.1.7, p. 358). *)
Lemma deformation_mass_sum p (r : seq nat) (F : nat -> C p) :
  (M p (\sum_(i <- r) F i) <= \sum_(i <- r) M p (F i))%E.
Proof.
elim: r=> [|i r ih]; first by rewrite !big_nil current_mass_zero.
rewrite !big_cons; apply: le_trans (admissible_mass_triangle _ _) _.
exact: leeD.
Qed.

(** Source for [deformation_sum_le]: supporting lemma for the
    estimates of Federer 4.2.9, p. 407: a finite sum of extended reals,
    each at most c, is at most (number of terms) c. *)
Lemma deformation_sum_le (r : seq nat) (F : nat -> \bar R) (c : R) :
  (forall i, i \in r -> (F i <= c%:E)%E) ->
  (\sum_(i <- r) F i <= ((size r)%:R * c)%:E)%E.
Proof.
elim: r=> [|i r ih] hF; first by rewrite big_nil /= mulr0n mul0r.
rewrite big_cons /= mulrS mulrDl mul1r EFinD.
apply: leeD; first by apply: hF; rewrite inE eqxx.
by apply: ih=> l hl; apply: hF; rewrite inE hl orbT.
Qed.

Hypothesis hn : (0 < n)%N.

(** Source for [deformation_translated_null]: supporting lemma for
    Federer 4.2.9, p. 406: ||P||{u_k o tau_a = 0} = ||P||{v_k = 0} = 0
    for a v_k admissible current P, since v_k = (u_k o tau_a)/n with
    n > 0. *)
Lemma deformation_translated_null k a p (P : C p) (hR : rep p P) :
  is_admissible_degree_current (v k a) P ->
  mu p P hR [set z : UT | u k (set_val z + a) = 0] = 0%E.
Proof.
move=> hP; have [h0 _] := hP.2 hR.
have -> : [set z : UT | u k (set_val z + a) = 0] =
    [set z : UT | v k a (set_val z) = 0].
  apply/seteqP; split=> z /= hz; first by rewrite /deformation_weight hz mul0r.
  move: hz; rewrite /deformation_weight=> /eqP.
  by rewrite mulf_eq0 invr_eq0 pnatr_eq0 (negbTE (lt0n_neq0 hn)) orbF=> /eqP.
exact: h0.
Qed.

(** Source for [deformation_push_mass]: M[(g_i)#v_k T] <= ||T||(v_k^-p)
    <= n^p ||T||((u_k o tau_a)^-p) for k <= i <= n + 1, by 4.2.2,
    p. 397, Federer 4.2.9, p. 407 ("M[(sigma_m o tau_a)#v T] <= ...").
    *)
Lemma deformation_push_mass k i a p (T : C p) (hR : rep p T) :
  (k <= n)%N -> (k <= i)%N -> (i <= n.+1)%N ->
  is_admissible_current (v k a) T ->
  (M p (deformation_push k i a T) <=
    (n%:R ^+ p)%:E * admissible_weight_integral (fun x => u k (x + a)) hR p)%E.
Proof.
move=> hkn hki hin hT.
have hf := @deformation_map_admissible R n k i a hn hkn hki hin.
rewrite (deformation_push_eq hf hT).
have [_ _ hM _] := federer_4_2_2_pushforward (hv k a) hf hT.
apply: le_trans hM _.
rewrite (Prop_irrelevance (admissible_current_degree hT).1.1.1 hR).
have hTd := admissible_current_degree hT.
exact: deformation_weight_integral_le hn (leqnn k)
  (deformation_translated_null hR hTd).
Qed.

(** Source for [deformation_push_mass_le]: [deformation_push_mass] with
    a bound c for ||T||((u_k o tau_a)^-p), Federer 4.2.9, p. 407. *)
Lemma deformation_push_mass_le k i a p (T : C p) (hR : rep p T) (c : R) :
  (k <= n)%N -> (k <= i)%N -> (i <= n.+1)%N ->
  is_admissible_current (v k a) T ->
  (admissible_weight_integral (fun x => u k (x + a)) hR p <= c%:E)%E ->
  (M p (deformation_push k i a T) <= (n%:R ^+ p * c)%:E)%E.
Proof.
move=> hkn hki hin hT hI.
apply: le_trans (deformation_push_mass hR hkn hki hin hT) _.
rewrite EFinM; apply: lee_wpmul2l; last exact: hI.
by rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

(** Source for [deformation_step_mass]: for k <= i <= n and a in A,
      M[H_v_k(g_i, g_(i+1))T] <= ||T||(|g_(i+1) - g_i| v_k^-p)
        <= n^(1/2) n^p ||T||((u_k o tau_a)^-p)
        <= n^(p+1) ||T||((u_k o tau_a)^-p),
    by 4.2.2, p. 397, and |g_(i+1) - g_i| <= n^(1/2) on {u_k o tau_a >
    0}, which has full ||T|| measure, Federer 4.2.9, p. 407. *)
Lemma deformation_step_mass k i a p (T : C p) (hR : rep p T) :
  (k <= n)%N -> (k <= i)%N -> (i <= n)%N -> cubical_unit_cube a ->
  is_admissible_current (v k a) T ->
  (M (1 + p) (deformation_step k i a T) <=
    (n%:R ^+ p.+1)%:E *
      admissible_weight_integral (fun x => u k (x + a)) hR p)%E.
Proof.
move=> hkn hki hin ha hT.
have hf := @deformation_map_admissible R n k i a hn hkn hki (leqW hin).
have hg' := @deformation_map_admissible R n k i.+1 a hn hkn (leqW hki) hin.
rewrite (deformation_step_eq hf hg' hT).
have [_ _ hM] := federer_4_2_2_deformation_chain (hv k a) hf hg' hT.
apply: le_trans hM _.
rewrite (Prop_irrelevance (admissible_current_degree hT).1.1.1 hR).
have hm : is_measure (mu p T hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hR)).
have [h0 _] := (admissible_current_degree hT).2 hR.
rewrite /admissible_weight_integral -(measure_upper_integral_positive_scale
  hm); last by rewrite exprn_gt0 // ltr0n.
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ h0).
move=> z hz /=; apply: contrapT=> hne; apply: hz.
have hpos : 0 < u k (set_val z + a).
  rewrite lt0r; apply/andP; split.
    by apply/eqP=> hz0; apply: hne; rewrite /deformation_weight hz0 mul0r.
  by have /andP [] := federer_4_2_6_weight_bounds k (set_val z + a).
have hposi : 0 < u i (set_val z + a).
  exact: lt_le_trans hpos (cubical_retraction_weight_le _ hki).
have hd := deformation_map_step_displacement hin hposi ha.
exists (NX (g i.+1 a (set_val z) - g i a (set_val z)) *
  admissible_weight_power (v k a) p (set_val z))%:E.
exists ((n%:R ^+ p.+1)%:E *
  (admissible_weight_power (fun y => u k (y + a)) p (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power (fun y => u k (y + a)) p (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
rewrite -EFinM lee_fin deformation_weight_power exprS -mulrA.
apply: ler_wpM2r; last exact: le_trans hd (deformation_sqrt_le R hn).
apply: mulr_ge0; first by rewrite exprn_ge0 ?ler0n.
rewrite /admissible_weight_power exprn_ge0 // invr_ge0; exact: ltW.
Qed.

(** Source for [deformation_step_mass_le]: [deformation_step_mass] with
    a bound c for ||T||((u_k o tau_a)^-p), Federer 4.2.9, p. 407. *)
Lemma deformation_step_mass_le k i a p (T : C p) (hR : rep p T) (c : R) :
  (k <= n)%N -> (k <= i)%N -> (i <= n)%N -> cubical_unit_cube a ->
  is_admissible_current (v k a) T ->
  (admissible_weight_integral (fun x => u k (x + a)) hR p <= c%:E)%E ->
  (M (1 + p) (deformation_step k i a T) <= (n%:R ^+ p.+1 * c)%:E)%E.
Proof.
move=> hkn hki hin ha hT hI.
apply: le_trans (deformation_step_mass hR hkn hki hin ha hT) _.
rewrite EFinM; apply: lee_wpmul2l; last exact: hI.
by rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

(** Source for [deformation_chain_mass_le]: M(sum_(i=k)^n
    H_v_k(g_i, g_(i+1))T) <= (n + 1 - k) n^(p+1) c whenever
    ||T||((u_k o tau_a)^-p) <= c, Federer 4.2.9, pp. 407-408 (the
    estimates of M(S) and M(Q)). *)
Lemma deformation_chain_mass_le k a p (T : C p) (hR : rep p T) (c : R) :
  (k <= n)%N -> cubical_unit_cube a -> is_admissible_current (v k a) T ->
  (admissible_weight_integral (fun x => u k (x + a)) hR p <= c%:E)%E ->
  (M (1 + p) (deformation_chain k a T) <=
    ((n.+1 - k)%:R * (n%:R ^+ p.+1 * c))%:E)%E.
Proof.
move=> hkn ha hT hI.
rewrite /deformation_chain; apply: le_trans (deformation_mass_sum _ _) _.
have -> : (n.+1 - k)%N = size (index_iota k n.+1).
  by rewrite /index_iota size_iota.
apply: deformation_sum_le=> i; rewrite mem_index_iota=> /andP [hki hin].
exact: deformation_step_mass_le hkn hki hin ha hT hI.
Qed.

(** Source for [deformation_integral_bound_boundary]: the bound c_B of
    [deformation_boundary_bound] for ||dT||((u_j o tau_a)^-j): it is
    M(dT) itself for j = 0, and the hypothesis from 4.2.7(2) for
    j > 0, Federer 4.2.9, p. 407. *)
Lemma deformation_integral_bound_boundary j a (B : C j) (hR : rep j B)
    (b : R) :
  M j B = b%:E ->
  (forall hR' : rep j B,
    (admissible_weight_integral (fun x => u j (x + a)) hR' j <=
      (2 * 'C(n, j)%:R)%:E * M j B)%E) ->
  (admissible_weight_integral (fun x => u j (x + a)) hR j <=
    (deformation_boundary_bound n j b)%:E)%E.
Proof.
rewrite /deformation_boundary_bound; case: j B hR=> [|j] B hR hMB hI /=.
  by rewrite deformation_weight_integral_zero hMB lexx.
by rewrite EFinM -hMB; exact: hI.
Qed.

(** Source for [deformation_mass_positive]: the estimates (2) of
    Federer 4.2.9, p. 406, for eps = 1, m = j + 1 <= n and a in A
    satisfying the hypotheses of p. 406 and the bounds of 4.2.7(2):
      M(P) <= gamma [M(T) + M(dT)],  M(dP) <= gamma M(dT),
      M(Q) <= gamma M(dT),           M(S) <= gamma M(T),
    with gamma = 2 n^(2m+2), proved on p. 407. *)
Theorem deformation_mass_positive j a (T : C j.+1) : (j < n)%N ->
  cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  (forall hR : rep j.+1 T,
    (admissible_weight_integral (fun x => u j.+1 (x + a)) hR j.+1 <=
      (2 * 'C(n, j.+1)%:R)%:E * M j.+1 T)%E) ->
  (forall hR : rep j (bd j T),
    (admissible_weight_integral (fun x => u j (x + a)) hR j <=
      (2 * 'C(n, j)%:R)%:E * M j (bd j T))%E) ->
  [/\ (M j.+1 (deformation_skeleton_part a T) <=
        (gamma j.+1)%:E * (M j.+1 T + M j (bd j T)))%E,
    (M j (bd j (deformation_skeleton_part a T)) <=
      (gamma j.+1)%:E * M j (bd j T))%E,
    (M j.+1 (deformation_boundary_part a T) <=
      (gamma j.+1)%:E * M j (bd j T))%E &
    (M j.+2 (deformation_homotopy_part a T) <=
      (gamma j.+1)%:E * M j.+1 T)%E].
Proof.
move=> hjn ha hTa hBa hIT hIB.
have hTv := deformation_current_admissible hn hTa hBa.
have hBw := deformation_boundary_admissible hn hBa.
have [t [ht0 hMT]] := current_finite_mass_value
  (normal_current_flat_finite_mass hTa.1).2.
have [b [hb0 hMB]] := current_finite_mass_value
  (normal_current_flat_finite_mass hBa.1).2.
pose hR : rep j.+1 T := hTa.1.1.1.
pose hRB : rep j (bd j T) := hBa.1.1.1.
pose cT := 2 * 'C(n, j.+1)%:R * t.
pose cB := deformation_boundary_bound n j b.
have hcT : (admissible_weight_integral (fun x => u j.+1 (x + a)) hR j.+1 <=
    cT%:E)%E.
  by rewrite /cT EFinM -hMT; exact: hIT.
have hcB : (admissible_weight_integral (fun x => u j (x + a)) hRB j <=
    cB%:E)%E.
  exact: deformation_integral_bound_boundary hMB hIB.
have [hcB0 hcB1 hcB2] := deformation_boundary_bound_le hn hjn hb0.
have hcT0 : 0 <= cT by rewrite /cT !mulr_ge0 ?ler0n.
have hcT1 : cT <= 2 * n%:R ^+ j.+1 * t.
  rewrite /cT; apply: ler_wpM2r=> //; apply: ler_wpM2l; first by rewrite ler0n.
  by rewrite -natrX ler_nat deformation_binomial_le.
have [hP hdP hQ hS] :=
  deformation_mass_constants hn hjn ht0 hb0 hcT0 hcT1 hcB1 hcB2.
split.
- have hPu := deformation_push_mass_le hjn (leqnn j.+1) (leqW hjn) hTv hcT.
  have hSt := deformation_step_mass_le (ltnW hjn) (leqnn j) (ltnW hjn) ha
    hBw hcB.
  have hPm : (M j.+1 (deformation_skeleton_part a T) <=
      (n%:R ^+ j.+1 * cT + n%:R ^+ j.+1 * cB)%:E)%E.
    rewrite /deformation_skeleton_part.
    apply: le_trans (admissible_mass_triangle _ _) _.
    rewrite current_mass_negate EFinD.
    exact: leeD hPu hSt.
  apply: le_trans hPm _.
  by rewrite hMT hMB -EFinD -EFinM lee_fin.
- rewrite (deformation_skeleton_part_boundary hn hjn hTa hBa).
  apply: le_trans (deformation_push_mass_le (ltnW hjn) (leqnn j)
    (leqW (ltnW hjn)) hBw hcB) _.
  by rewrite hMB -EFinM lee_fin.
- rewrite /deformation_boundary_part.
  apply: le_trans (deformation_chain_mass_le (ltnW hjn) ha hBw hcB) _.
  by rewrite hMB -EFinM lee_fin.
rewrite /deformation_homotopy_part.
apply: le_trans (deformation_chain_mass_le hjn ha hTv hcT) _.
by rewrite hMT -EFinM lee_fin.
Qed.

(** Source for [deformation_mass_zero]: the estimates (3) of Federer
    4.2.9, p. 406, for eps = 1, m = 0 and a in A with
    ||T||{u_0 o tau_a = 0} = 0: M(P) <= ||T||(v^0) = M(T) and
    M(S) <= (n + 1) n M(T) <= 2 n^2 M(T) = gamma M(T), proved on
    p. 408.  (Q = 0 by definition.) *)
Theorem deformation_mass_zero a (T : C 0%N) : cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u 0 (x + a)) T ->
  (M 0%N (deformation_skeleton_part_zero a T) <= M 0%N T)%E /\
  (M 1%N (deformation_homotopy_part a T) <= (gamma 0%N)%:E * M 0%N T)%E.
Proof.
move=> ha hTa.
have hTv : is_admissible_current (v 0 a) T :=
  deformation_degree_admissible hn (leqnn 0) hTa.
have [t [ht0 hMT]] := current_finite_mass_value
  (normal_current_flat_finite_mass hTa.1).2.
pose hR : rep 0%N T := hTa.1.1.1.
have hI : (admissible_weight_integral (fun x => u 0 (x + a)) hR 0 <=
    t%:E)%E.
  by rewrite deformation_weight_integral_zero hMT lexx.
split.
  rewrite /deformation_skeleton_part_zero.
  apply: le_trans (deformation_push_mass_le (leq0n n) (leqnn 0)
    (leq0n n.+1) hTv hI) _.
  by rewrite expr0 mul1r hMT lexx.
rewrite /deformation_homotopy_part.
apply: le_trans (deformation_chain_mass_le (leq0n n) ha hTv hI) _.
rewrite hMT -EFinM lee_fin.
exact (deformation_mass_constants_zero hn ht0).
Qed.
End DeformationTheoremMass.
