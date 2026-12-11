(** Federer (1969), 4.2.14, pp. 410-411: the second proof of Theorem
    4.2.14 for a normal cycle.  "Letting u(x) = dist(x, E) whenever
    x in R^n, we see from 4.2.1 that, for L^1 almost all positive
    numbers r, T_r = T restricted {x : u(x) <= r} in N_m(R^n) because
    dT_r = <T, u, r+>, and infer from 4.2.13 that
      F_C(T_r) <= 6 n^(2m+1) [||T_r||(R^n ~ E) + eps M(dT_r)
                              + eps M(T_r)]
    for every eps > 0 ..., hence F_C(T_r) <= 6 n^(2m+1) ||T||{x :
    0 < u(x) <= r}.  We conclude F_C(T restricted E) =
    lim_(r -> 0+) F_C(T_r) = 0, T restricted E = 0."
    Divergence: instead of the flat norm F_C of 4.1.16 the proof
    evaluates T_r = R + dS on a test form phi,
      |T_r(phi)| <= M(R) sup|phi| + M(S) sup|d phi|,
    lets eps -> 0 for fixed r, and then r -> 0+ along radii for which
    T_r is normal.  Here T has degree m = j + 1 < n, dT = 0, E = K is
    compact, and no integrality is used (the core rerun in 4.2.26). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP
  NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity NormOpenDomainLaws SmoothCompactSet
  IsotropyGroupTopology TopologicalBorel ArchimedeanReciprocal
  MetricSetDistanceUP MetricSetDistanceSealed MetricSetDistanceBasic
  MetricSetDistanceClosure CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentBoundary CurrentTestExteriorDerivative CurrentIntegrationCriterion
  CurrentCoefficientNorms
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation CurrentMassTestBound
  NormalCurrentsUP NormalCurrentBoundary IntegralCurrentInclusions
  CurrentSupportGeometry CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionIntersection CurrentMeasurableRestrictionWhole
  CurrentSlicesUP CurrentSliceNormal LebesgueScalarMeasure
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureContinuityAbove ExtendedRealOrderLimit IntegralGeometricMeasure
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityBallCover
  IntegralGeometricDeformation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralGeometricNullVariationLimit.
Variable R : realType.

(** Source for [integral_geometric_null_eps_limit]: Federer 4.2.14,
    p. 411, the passage eps -> 0 in "F_C(T_r) <= 6 n^(2m+1)
    [||T_r||(R^n ~ E) + eps M(dT_r) + eps M(T_r)] for every eps > 0":
    if x <= A + eps B for every eps > 0 and B >= 0, then x <= A.
    Supporting lemma. *)
Lemma integral_geometric_null_eps_limit (x A B : R) : 0 <= B ->
  (forall e, 0 < e -> x <= A + e * B) -> x <= A.
Proof.
move=> hB hx; apply/ler_addgt0Pr=> e he.
have hB1 : 0 < B + 1 by apply: le_lt_trans hB _; rewrite ltrDl ltr01.
apply: le_trans (hx (e / (B + 1)) (divr_gt0 he hB1)) _.
by rewrite lerD2l mulrAC ler_pdivrMr // ler_pM2l // lerDl ler01.
Qed.
End IntegralGeometricNullVariationLimit.

Section IntegralGeometricNullVariationCycle.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation DT p := (@current_test_space R h2 n Full hFull p).
Local Notation cv p := (@current_value R h2 n Full hFull p).
Local Notation dt p := (@current_test_exterior_derivative R h2 n p Full hFull).
Local Notation comass p phi x := (@current_form_comass R h2 n p
  (@current_test_value R h2 n Full hFull p phi x)).
Local Notation restr p T hR A hA :=
  (@current_measurable_restriction R h2 n p Full hFull T hR A hA).

Section NonemptyCycle.
Variables (j : nat) (T : C j.+1) (K : set XT).
Hypothesis hmn : (j.+1 < n)%N.
Hypothesis hT : normal j.+1 T.
Hypothesis hC : bd j T = 0.
Hypothesis hK : compact K.
Hypothesis hK0 : @integral_geometric_measure R n j.+1 (ltnW hmn) 1 K = 0.
Hypothesis hKe : K !=set0.
Local Notation hR := hT.1.1.
Local Notation hBT := hT.1.2.
Local Notation u := (@MetricSetDistance.value R XT K hKe).
Local Notation hd := (@MetricSetDistance.laws R XT K hKe).
Local Notation B := [set z : UT | K (set_val z)].
Local Notation cP := (n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R) : R).

(** Source for [integral_geometric_null_distance_lipschitz]: Federer
    4.2.14, p. 411, "u(x) = dist(x, E)": u is Lipschitzian with
    constant 1 (2.2.7, p. 64), as 4.2.1, p. 395, requires. *)
Lemma integral_geometric_null_distance_lipschitz :
  @is_metric_lipschitz R XT (real_line_metric R) setT u.
Proof.
exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _; rewrite real_line_metric_distanceE mul1r.
exact: (metric_set_distance_lipschitz_one hd x y).
Qed.

Local Notation hLip := integral_geometric_null_distance_lipschitz.
Local Notation hu :=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation sub r := (@current_slice_closed_sublevel R n Full u r).
Local Notation hsub r := (@current_slice_closed_sublevel_measurable R h2 n
  Full hFull u hu j.+1 T hR r).
Local Notation Tr r := (restr j.+1 T hR (sub r) (hsub r)).
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hu T hR hBT r).

(** Source for [integral_geometric_null_sublevel_boundary]: Federer
    4.2.14, p. 411, "dT_r = <T, u, r+>": since dT = 0, the boundary of
    T restricted to {u <= r} is the slice of 4.2.1, p. 395. *)
Lemma integral_geometric_null_sublevel_boundary r : bd j (Tr r) = slice r.
Proof.
rewrite current_slice_plus_closed_sublevel_form.
by rewrite [X in _ - X]measurable_restriction_zero_current // subr0.
Qed.

(** Source for [integral_geometric_null_sublevel_normal_ae]: Federer
    4.2.14, p. 411: "we see from 4.2.1 that, for L^1 almost all
    positive numbers r, T_r = T restricted {x : u(x) <= r} in
    N_m(R^n) because dT_r = <T, u, r+>". *)
Lemma integral_geometric_null_sublevel_normal_ae :
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | normal j.+1 (Tr r)].
Proof.
have hAe := @current_slice_plus_normal_ae R h2 n j Full hFull u hLip T hT.
apply: (measure_almost_everywhere_mono (@lebesgue_scalar_is_measure R) _ hAe).
move=> r /= hS; split; first split.
- exact: current_measurable_restriction_representable.
- by rewrite /= integral_geometric_null_sublevel_boundary; exact: hS.1.1.
- apply: (@current_support_compact_bound R h2 n j.+1 Full hFull
    (@Build_smooth_compact_set R X NX hNX Full
      (@current_support R h2 n Full hFull j.+1 T) (fun _ _ => Logic.I)
      hT.2)).
  exact: current_measurable_restriction_support_subset.
Qed.

(** Source for [integral_geometric_null_sublevel_value]: Federer 4.2.14,
    p. 411: "infer from 4.2.13 that F_C(T_r) <= 6 n^(2m+1)
    [||T_r||(R^n ~ E) + eps M(dT_r) + eps M(T_r)] for every eps > 0".
    In place of F_C (4.1.16): if T_r is normal and the comass of phi is
    at most a, then |T_r(phi)| <= a n^m 3 C(n, m) ||T_r||(R^n ~ E),
    from T_r = R + dS ([integral_geometric_deformation_estimate]),
    |T_r(phi)| <= a M(R) + a' M(S) with a' bounding the comass of
    d phi, and eps -> 0. *)
Lemma integral_geometric_null_sublevel_value r (phi : DT j.+1) (a b : R)
    (hRr : rep j.+1 (Tr r)) :
  normal j.+1 (Tr r) -> 0 < a ->
  (forall x, Full x -> comass j.+1 phi x <= a) ->
  mu j.+1 (Tr r) hRr [set z : UT | ~ K (set_val z)] = b%:E ->
  `|cv j.+1 (Tr r) phi| <= a * cP * b.
Proof.
move=> hTr ha hphi hb.
have [a' [ha' hdphi]] := @current_test_positive_comass_bound R h2 n j.+2
  Full hFull (dt j.+1 phi).
have [bT [hbT0 hbTE]] := current_finite_mass_value
  (normal_current_flat_finite_mass hTr).2.
have [bB [hbB0 hbBE]] := current_finite_mass_value
  (normal_current_flat_finite_mass (normal_current_boundary hTr)).2.
have hC0 : 0 <= 2 * Num.sqrt n%:R * n%:R ^+ j * (3 * 'C(n, j)%:R) :> R.
  by rewrite !mulr_ge0 ?exprn_ge0 ?sqrtr_ge0 ?ler0n.
have hC1 : 0 <= 2 * Num.sqrt n%:R * n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R) :> R.
  by rewrite !mulr_ge0 ?exprn_ge0 ?sqrtr_ge0 ?ler0n.
apply: (@integral_geometric_null_eps_limit R _ _
  (a * (2 * Num.sqrt n%:R * n%:R ^+ j * (3 * 'C(n, j)%:R)) * bB +
   a' * (2 * Num.sqrt n%:R * n%:R ^+ j.+1 * (3 * 'C(n, j.+1)%:R)) * bT)).
  by apply: addr_ge0; apply: mulr_ge0=> //; apply: mulr_ge0=> //; exact: ltW.
move=> e he.
have [P [S [hPN hSN hTPS hSM hPM]]] :=
  integral_geometric_deformation_estimate hTr he hK hK0.
have [p [hp0 hpE]] := current_finite_mass_value
  (normal_current_flat_finite_mass hPN).2.
have [s [hs0 hsE]] := current_finite_mass_value
  (normal_current_flat_finite_mass hSN).2.
have hp := hPM hRr.
rewrite hpE hb hbBE -!EFinM -EFinD lee_fin in hp.
rewrite hsE hbTE -EFinM lee_fin in hSM.
have hvP := current_finite_mass_test_bound hpE ha hphi.
have hvS := current_finite_mass_test_bound hsE ha' hdphi.
have hval : cv j.+1 (Tr r) phi = cv j.+1 P phi + cv j.+2 S (dt j.+1 phi).
  rewrite hTPS -[cv j.+1 (P + _)]hom_as_linearE linearD.
  by rewrite hom_addE !hom_as_linearE current_boundary_evaluation.
rewrite hval.
apply: le_trans (ler_normD _ _) _.
apply: le_trans (lerD hvP hvS) _.
apply: le_trans (lerD (ler_wpM2l (ltW ha) hp) (ler_wpM2l (ltW ha') hSM)) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [integral_geometric_null_restricted_value]: Federer
    4.2.14, p. 411, "F_C(T restricted E) = lim_(r -> 0+) F_C(T_r)":
    for r >= 0 the set E lies in {u <= r}, hence
    T restricted E = T_r - T_r restricted (R^n ~ E) (4.1.7, p. 356),
    and [integral_geometric_null_sublevel_value] gives
      |(T restricted E)(phi)|
        <= a (n^m 3 C(n, m) + 1) ||T||({u <= r} ~ E)
    whenever T_r is normal and the comass of phi is at most a. *)
Lemma integral_geometric_null_restricted_value r (phi : DT j.+1) (a b : R)
    (hB : measure_measurable (mu j.+1 T hR) B) :
  0 <= r -> normal j.+1 (Tr r) -> 0 < a ->
  (forall x, Full x -> comass j.+1 phi x <= a) ->
  mu j.+1 T hR (sub r `&` ~` B) = b%:E ->
  `|cv j.+1 (restr j.+1 T hR B hB) phi| <= a * (cP + 1) * b.
Proof.
move=> hr hTr ha hphi hb.
have hm : is_measure (mu j.+1 T hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hR)).
have hRr := @current_measurable_restriction_representable R h2 n j.+1 Full
  hFull T hR (sub r) (hsub r).
have hBc := measure_measurable_complement hB.
have hBr := @current_measurable_restriction_set_measurable R h2 n j.+1 Full
  hFull T hR (sub r) (hsub r) hRr B hB.
have hBcr := @current_measurable_restriction_set_measurable R h2 n j.+1 Full
  hFull T hR (sub r) (hsub r) hRr (~` B) hBc.
have hsB := @measure_measurable_intersection R UT (mu j.+1 T hR) hm (sub r) B
  (hsub r) hB.
have e1 := @current_measurable_restriction_intersection R h2 n j.+1 Full
  hFull T hR (sub r) (hsub r) hRr B hB hBr hsB.
have hset : sub r `&` B = B.
  apply/seteqP; split=> [z [] //|z hz]; split=> //.
  change (u (set_val z) <= r).
  by rewrite (metric_set_distance_member hd hz).
have e2 := @current_measurable_restriction_set_congruence R h2 n j.+1 Full
  hFull T hR (sub r `&` B) B hsB hB hset.
have hPair := @current_measurable_restriction_complement_pair R h2 n j.+1
  Full hFull (Tr r) hRr B (~` B) hBr hBcr.
have hsplit : Tr r = restr j.+1 (Tr r) hRr B hBr +
    restr j.+1 (Tr r) hRr (~` B) hBcr.
  apply: hPair=> z; split=> [hz hn|hz]; first exact: hn hz.
  exact: (contrapT hz).
have hsum : cv j.+1 (Tr r) phi = cv j.+1 (restr j.+1 (Tr r) hRr B hBr) phi +
    cv j.+1 (restr j.+1 (Tr r) hRr (~` B) hBcr) phi.
  rewrite {1}hsplit -[cv j.+1 (_ + _)]hom_as_linearE linearD.
  by rewrite hom_addE !hom_as_linearE.
rewrite e1 e2 in hsum.
have hb' : mu j.+1 (Tr r) hRr [set z : UT | ~ K (set_val z)] = b%:E.
  rewrite (current_measurable_restriction_variation hRr); exact: hb.
have hv1 := integral_geometric_null_sublevel_value hTr ha hphi hb'.
have hMc : M j.+1 (restr j.+1 (Tr r) hRr (~` B) hBcr) = b%:E.
  rewrite current_measurable_restriction_mass.
  rewrite (current_measurable_restriction_variation hRr); exact: hb.
have hv2 := current_finite_mass_test_bound hMc ha hphi.
have -> : cv j.+1 (restr j.+1 T hR B hB) phi = cv j.+1 (Tr r) phi -
    cv j.+1 (restr j.+1 (Tr r) hRr (~` B) hBcr) phi by rewrite hsum addrK.
apply: le_trans (ler_normB _ _) _.
apply: le_trans (lerD hv1 hv2) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [integral_geometric_null_variation_cycle_nonempty]:
    Federer 4.2.14, pp. 410-411, second proof, for a normal cycle T of
    degree m = j + 1 < n and a nonempty compact set E = K with
    I^m_1(K) = 0: ||T||(K) = 0.  "We conclude F_C(T restricted E) =
    lim_(r -> 0+) F_C(T_r) = 0, T restricted E = 0": the limit is
    taken along radii r < 1/(k+1) for which T_r is normal (2.5.17,
    p. 111), and ||T||({u <= 1/(k+1)} ~ E) -> 0 by 2.1.5(2), p. 55,
    because E = {u = 0}. *)
Theorem integral_geometric_null_variation_cycle_nonempty :
  mu j.+1 T hR B = 0%E.
Proof.
have hm : is_measure (mu j.+1 T hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hR)).
have hKc : closed K := compact_closed (@metric_hausdorff R XT) hK.
have hBcl : closed B.
  exact: ((@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT Full) K hKc).
have hB : measure_measurable (mu j.+1 T hR) B :=
  current_slice_borel_set_measurable hR (closed_borel_set hBcl).
have hBc := measure_measurable_complement hB.
have hcP : 0 <= cP by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n.
rewrite -(current_measurable_restriction_mass hB).
suff -> : restr j.+1 T hR B hB = 0 by exact: current_mass_zero.
apply: (@current_values_extensional R h2 n j.+1 Full hFull)=> phi.
rewrite (lin0 (hom_linear (@current_value R h2 n Full hFull j.+1))) hom_zeroE.
have [a [ha hphi]] := @current_test_positive_comass_bound R h2 n j.+1
  Full hFull phi.
have hc : 0 <= a * (cP + 1).
  by apply: mulr_ge0; [exact: ltW | exact: addr_ge0 hcP ler01].
apply/eqP; rewrite -normr_le0.
apply: (@integral_geometric_null_eps_limit R _ 0 (a * (cP + 1)) hc).
move=> e he; rewrite add0r.
pose F k := sub (k.+1%:R^-1) `&` ~` B.
have hFm k : measure_measurable (mu j.+1 T hR) (F k) :=
  @measure_measurable_intersection R UT (mu j.+1 T hR) hm _ _ (hsub _) hBc.
have hFdec k l : (k <= l)%N -> F l `<=` F k.
  move=> hkl z [hz1 hz2]; split=> //.
  have hz : u (set_val z) <= l.+1%:R^-1 := hz1.
  change (u (set_val z) <= k.+1%:R^-1); apply: le_trans hz _.
  by rewrite lef_pV2 ?posrE ?ltr0Sn // ler_nat ltnS.
have hfin : (mu j.+1 T hR setT < +oo)%E.
  rewrite -(current_represented_mass_total hR).
  exact: (normal_current_flat_finite_mass hT).2.
have hF0 : (mu j.+1 T hR (F 0%N) < +oo)%E.
  exact: le_lt_trans (measure_mono hm (@subsetT _ (F 0%N))) hfin.
have [_ [_ hlim]] := measure_continuity_above hm hFm hFdec hF0.
have hcap : \bigcap_k F k = set0.
  apply/seteqP; split; last exact: sub0set.
  move=> z hz.
  have hz0 : u (set_val z) = 0.
    apply/eqP; rewrite eq_le (metric_set_distance_nonnegative hd) andbT.
    rewrite leNgt; apply/negP=> hpos.
    have [k hk] := real_reciprocal_below hpos.
    have hk' : u (set_val z) <= k.+1%:R^-1 := (hz k I).1.
    by move: hk'; rewrite leNgt hk.
  apply: (hz 0%N I).2; apply: hKc.
  exact: (metric_set_distance_zero_closure hd _).1 hz0.
rewrite hcap (measure_empty hm) in hlim.
have he' : (0 < e%:E)%E by rewrite lte_fin.
have [N hN] := hlim _ he'.
have hrho : 0 < N.+1%:R^-1 :> R by rewrite invr_gt0 ltr0Sn.
have [r [/andP [hr0 hr1] hTr]] :=
  ae_exists_below integral_geometric_null_sublevel_normal_ae hrho.
have hsubF : sub r `&` ~` B `<=` F N.
  move=> z [hz1 hz2]; split=> //.
  have hz : u (set_val z) <= r := hz1.
  exact: (le_trans hz (ltW hr1)).
have hbm : (mu j.+1 T hR (sub r `&` ~` B) < e%:E)%E.
  exact: le_lt_trans (measure_mono hm hsubF) (hN N (leqnn N)).
have hx0 := measure_nonnegative hm (sub r `&` ~` B).
have [b [hb0 hbE]] : exists b : R,
    0 <= b /\ mu j.+1 T hR (sub r `&` ~` B) = b%:E.
  have hxf : mu j.+1 T hR (sub r `&` ~` B) \is a fin_num.
    by rewrite ge0_fin_numE // (lt_trans hbm) // ltry.
  exists (fine (mu j.+1 T hR (sub r `&` ~` B))).
  by split; [exact: fine_ge0 | rewrite fineK].
have hv := integral_geometric_null_restricted_value hB (ltW hr0) hTr ha hphi
  hbE.
apply: le_trans hv _.
have hbe : b <= e by move: hbm; rewrite hbE lte_fin=> /ltW.
rewrite [e * _]mulrC; exact: (ler_wpM2l hc hbe).
Qed.
End NonemptyCycle.

(** Source for [integral_geometric_null_variation_cycle]: Federer
    4.2.14, pp. 410-411, the second proof after the reductions "we may
    assume that E is compact" and "we may also assume that dT = 0 and
    m < n": if T in N_m(R^n), dT = 0, 0 < m < n, E is compact and
    I^m_1(E) = 0, then ||T||(E) = 0.  Here m = j + 1, E = K, the
    variation is taken for any representability witness hR, and
    I^m_1 with the proof m <= n obtained from m < n.  No integrality
    is used. *)
Theorem integral_geometric_null_variation_cycle j (T : C j.+1) (K : set XT)
    (hmn : (j.+1 < n)%N) :
  normal j.+1 T -> bd j T = 0 -> compact K ->
  @integral_geometric_measure R n j.+1 (ltnW hmn) 1 K = 0 ->
  forall hR : rep j.+1 T, mu j.+1 T hR [set z : UT | K (set_val z)] = 0%E.
Proof.
move=> hT hC hK hK0 hR.
have hm : is_measure (mu j.+1 T hR) := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n j.+1 Full hFull T hR)).
case: (pselect (K !=set0))=> [hKe|hKe].
  rewrite (Prop_irrelevance hR hT.1.1).
  exact: (integral_geometric_null_variation_cycle_nonempty hT hC hK hK0 hKe).
have -> : [set z : UT | K (set_val z)] = set0.
  apply/seteqP; split; last exact: sub0set.
  by move=> z hz; apply: hKe; exists (set_val z).
exact: (measure_empty hm).
Qed.
End IntegralGeometricNullVariationCycle.
