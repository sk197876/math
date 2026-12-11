(** Federer (1969), 4.2.7, printed pp. 404–405: "Let u_m, A be as in
    4.2.6, and 0^{-m} = oo.
    (1) If rho is a Radon measure over R^n, then
      int_A int (u_m o tau_a)^{-m} drho dL^n a = (n m) rho(R^n) L^n(A).
    (2) If rho_i are Radon measures over R^n and 0 <= m_i <= n are
    integers for i = 1, ..., k, then the set of all points a in A such
    that int (u_(m_i) o tau_a)^{-m_i} drho_i <= k (n m_i) rho_i(R^n) for
    i = 1, ..., k has positive L^n measure."
    Here tau_a(w) = a + w (2.7.16, p. 133), and (u_m)^{-m} is the
    [0,oo] valued function [cubical_weight_power] with the value oo on
    {u_m = 0}, also for m = 0. The proof of (1) applies Fubini's theorem
    (2.6.2(4), p. 115) to the L^n x rho measurable function
    (a,w) |-> (u_m(a + w))^{-m} on A x R^n; for each w the inner L^n
    integral over A equals 2^n (n m) by [cubical_periodic_weight_integral],
    the third equation of Federer's proof (p. 405). The proof of (2)
    follows Federer's: if the set had measure zero, L^n almost every a in
    A would lie in one of the sets on which the ith inner integral
    exceeds k (n m_i) rho_i(R^n), and the strict threshold estimate
    applied to (1) bounds the measure of the ith set by L^n(A)/k
    strictly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology FiniteCoordinates
  ExtendedRealOrderTopology CountableOrderIntervals PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  PartialProductSections PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableZeroExtension MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral
  MeasureConullZeroIntegral MeasureSubsetIntegral
  MeasureSubsetConstantIntegral ProductMeasure ProductFunctionFubini
  ParameterizedIntegralUP ParameterizedIntegral CountablyMeasurableUP
  CountablyMeasurableFunctions CountablyMeasurableNullModification
  CountableBorelProduct BorelRegularMeasureUP RadonMeasureUP
  RadonBorelRegularity RadonCompactCoverCountablyMeasurable
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanAdditiveGroup
  TopologicalGroupUP TopologicalBorel TopologicalProductMaps CubicalRetraction
  CubicalRetractionSymmetry CubicalRetractionIntegralWeight
  CubicalRetractionIntegralSimplex CubicalRetractionIntegralPeriodic
  CubicalRetractionIntegralThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RetractionIntegral.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation f := (@cubical_weight_power R n).
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).
Local Notation total := partial_function_total.

(** Source for [federer_4_2_7_1]: Federer 4.2.7(1), p. 404, with proof
    on p. 405: for a Radon measure rho over R^n and 0 <= m <= n,
      int_A int (u_m o tau_a)^{-m} drho dL^n a = (n m) rho(R^n) L^n(A),
    where the inner integral is the function of a defined where the
    rho integral of (u_m o tau_a)^{-m} exists (2.6.2(4), p. 115). *)
Theorem federer_4_2_7_1 (rho : set E -> \bar R) m :
  is_measure rho -> is_radon_measure rho -> (m <= n)%N ->
  is_measure_subset_integral Leb A
    (parameterized_integral rho
      (fun a => total (fun w => f m (a + w))))
    ('C(n, m)%:R%:E * rho setT * Leb A)%E.
Proof.
move=> hrho hrr hmn.
have hP := product_measure_is_measure hLeb hrho.
have hrc : measure_countably_measurable rho setT.
  apply: (@radon_compact_cover_countably_measurable R E rho hrho hrr
    (fun j : nat => [set x : E | `|x - 0| <= j%:R])).
    by move=> j; exact: euclidean_closed_ball_compact.
  move=> x _; exists (Num.truncn `|x|).+1=> //=.
  rewrite subr0; have /andP [_ h] := truncn_itv (normr_ge0 x).
  exact: ltW.
have [_ [hPr hPc]] := countable_borel_product_background hLeb hrho
  (euclidean_countable_open_base R n) (euclidean_countable_open_base R n)
  (euclidean_lebesgue_borel_regular R n) (radon_borel_regular hrho hrr)
  (euclidean_lebesgue_countably_measurable R n) hrc.
pose F := ext [set p : E * E | A p.1]
  (total (fun p : E * E => f m (p.1 + p.2))).
have hFm : is_measure_measurable_function (product_measure hLeb hrho) F.
  apply: (measurable_zero_extension hP (0 : extended_real_line R)).
    apply: (borel_regular_borel_measurable hP hPr); apply: closed_borel_set.
    exact: (preimage_closed (fun p _ => @first_projection_continuous E E p)
      (@cubical_unit_cube_closed R n)).
  apply: (cubical_weight_power_measurable hP
    (phi := fun p : E * E => p.1 + p.2) m).
    move=> U hU; apply: (borel_regular_borel_measurable hP hPr).
    exact: open_borel_set.
  exact: (topological_group_mul_continuous
    (@euclidean_additive_topological_group R n)).
have hFp : measure_almost_everywhere (product_measure hLeb hrho)
    (partial_extended_nonnegative_locus F).
  rewrite /measure_almost_everywhere.
  have -> : ~` partial_extended_nonnegative_locus F = set0.
    apply/seteqP; split=> p // hp; apply: hp.
    case: (pselect (A p.1))=> hp.
      exists (f m (p.1 + p.2)); split; last exact: cubical_weight_power_ge0.
      by apply/partial_function_zero_extension_graph; left.
    exists 0%E; split=> //.
    by apply/partial_function_zero_extension_graph; right.
  exact: (measure_empty hP).
have hI := (nonnegative_measurable_function_integral hP hFm hFp).1.
have hFc := countably_measurable_function_on_countable_source hP
  (@extended_real_zero_closed R) hPc hFm.
have [hv hh] := product_function_fubini hI hFc.
pose C2 : \bar R := (2 ^ n * 'C(n, m))%:R%:E.
have hhs w : is_measure_integral Leb
    (partial_product_horizontal_section F w) C2.
  apply: (measure_integral_graph_equivalent _
    (@cubical_periodic_weight_integral R n m w hmn))=> a z.
  by rewrite /= !partial_function_zero_extension_graph /= [w + a]addrC.
have hI2 : is_measure_integral rho (total (fun _ : E => C2))
    (measure_lower_integral (product_measure hLeb hrho) F).
  apply: (measure_integral_graph_equivalent _ hh)=> w z; split.
    move=> /parameterized_integral_specification h.
    by rewrite /= (measure_integral_unique h (hhs w)).
  by move=> /= <-; apply/parameterized_integral_specification; exact: hhs.
have hC2 : (0 <= C2)%E by rewrite lee_fin ler0n.
have hconst : is_measure_integral rho (total (fun _ : E => C2))
    (C2 * rho setT)%E.
  apply: (measure_integral_graph_equivalent _
    (measure_nonnegative_constant_subset_integral hrho
      (measure_measurable_whole hrho) hC2))=> w z.
  rewrite partial_function_zero_extension_graph /=.
  split; first by case=> [[_ h]|[h _]] //; exfalso; exact: h.
  by move=> h; left.
have eI := measure_integral_unique hI2 hconst.
rewrite /is_measure_subset_integral.
have -> : ('C(n, m)%:R%:E * rho setT * Leb A)%E =
    measure_lower_integral (product_measure hLeb hrho) F.
  rewrite eI (@cubical_unit_cube_measure R n) /C2 natrM EFinM natrXE.
  by rewrite muleC muleA.
have hzero a : ~ A a ->
    is_measure_integral rho (partial_product_vertical_section F a) 0%E.
  move=> ha; apply: (measure_almost_zero_integral hrho).
  have -> : [set w | partial_function_graph
      (partial_product_vertical_section F a) w 0%E] = setT.
    apply/seteqP; split=> w // _ /=.
    by apply/partial_function_zero_extension_graph; right.
  exact: (measure_almost_everywhere_true hrho).
apply: (measure_integral_graph_equivalent _ hv)=> a v.
rewrite [X in _ <-> X]partial_function_zero_extension_graph.
split.
  move=> /parameterized_integral_specification h.
  case: (pselect (A a))=> ha; last first.
    by right; split=> //; exact: (measure_integral_unique h (hzero a ha)).
  left; split=> //; apply/parameterized_integral_specification.
  apply: (measure_integral_graph_equivalent _ h)=> w z.
  rewrite /= partial_function_zero_extension_graph /=.
  split; first by case=> [[_ h']|[h' _]] //; case: (h' ha).
  by move=> h'; left.
case=> [[ha /parameterized_integral_specification h]|[ha ->]];
  apply/parameterized_integral_specification; last exact: hzero.
apply: (measure_integral_graph_equivalent _ h)=> w z.
rewrite /= partial_function_zero_extension_graph /=.
split; first by move=> h'; left.
by case=> [[_ h']|[h' _]] //; case: (h' ha).
Qed.

(** Source for [federer_4_2_7_2]: Federer 4.2.7(2), p. 404, with the
    proof on p. 405: for Radon measures rho_i over R^n and integers
    0 <= m_i <= n (i = 1, ..., k), the set of the points a in A such
    that int (u_(m_i) o tau_a)^{-m_i} drho_i <= k (n m_i) rho_i(R^n)
    for i = 1, ..., k has positive L^n measure. *)
Theorem federer_4_2_7_2 k (rho : 'I_k -> set E -> \bar R)
    (m : 'I_k -> nat) :
  (forall i, is_measure (rho i)) -> (forall i, is_radon_measure (rho i)) ->
  (forall i, (m i <= n)%N) ->
  (0 < Leb [set a | A a /\ forall i, exists2 v,
    is_measure_integral (rho i) (total (fun w => f (m i) (a + w))) v &
    (v <= (k * 'C(n, m i))%:R%:E * rho i setT)%E])%E.
Proof.
move=> hrho hrr hmn.
pose g i a := total (fun w => f (m i) (a + w)).
pose G i a := measure_lower_integral (rho i) (g i a).
have hG i a : is_measure_integral (rho i) (g i a) (G i a) /\
    (0 <= G i a)%E.
  apply: (nonnegative_measurable_function_integral (hrho i)).
    apply: (cubical_weight_power_measurable (hrho i)
      (phi := euclidean_translation a) (m i)).
      exact: (radon_open_measurable (hrr i)).
    exact: euclidean_translation_continuous.
  rewrite /measure_almost_everywhere.
  have -> : ~` partial_extended_nonnegative_locus (g i a) = set0.
    apply/seteqP; split=> w // hw; apply: hw.
    by exists (f (m i) (a + w)); split=> //; exact: cubical_weight_power_ge0.
  exact: (measure_empty (hrho i)).
have h1 i : is_measure_subset_integral Leb A (total (G i))
    ('C(n, m i)%:R%:E * rho i setT * Leb A)%E.
  apply: (measure_integral_graph_equivalent _
    (federer_4_2_7_1 (hrho i) (hrr i) (hmn i)))=> a v.
  rewrite !partial_function_zero_extension_graph /=.
  split=> [[[ha /parameterized_integral_specification h]|h]|[[ha h]|h]];
    [left; split=> //|by right|left; split=> //|by right].
    exact: (measure_integral_unique (hG i a).1 h).
  by apply/parameterized_integral_specification; rewrite -h; exact: (hG i a).1.
pose K i : \bar R := ((k * 'C(n, m i))%:R%:E * rho i setT)%E.
have hK0 i : (0 <= K i)%E.
  by rewrite mule_ge0 ?lee_fin ?ler0n ?(measure_nonnegative (hrho i)).
pose bad i := partial_function_preimage (ext A (total (G i)))
  [set y | (K i < y)%E].
have hA2 : Leb A = (2 ^+ n)%:R%:E := @cubical_unit_cube_measure R n.
have hk0 (i : 'I_k) : (0 < k)%N := leq_ltn_trans (leq0n i) (ltn_ord i).
have hbA i : bad i `<=` A.
  move=> a [y [hy hKy]]; move: hy.
  rewrite partial_function_zero_extension_graph=> -[[ha _] //|[_ hy0]].
  by move: hKy; rewrite /= hy0 ltNge hK0.
have hbf i : Leb (bad i) = (fine (Leb (bad i)))%:E.
  rewrite fineK // ge0_fin_numE; last exact: (measure_nonnegative hLeb).
  by apply: (le_lt_trans (measure_mono hLeb (hbA i))); rewrite hA2 ltry.
have hbad i : k%:R * fine (Leb (bad i)) < (2 ^+ n)%:R.
  have hbm : measure_measurable Leb (bad i).
    exact: (measurable_function_open_preimage (h1 i).1
      (order_strict_upper_ray_open _)).
  have hboo : (Leb (bad i) < +oo)%E by rewrite hbf ltry.
  have hx0 : 0 <= fine (Leb (bad i)).
    by rewrite -lee_fin -hbf; exact: (measure_nonnegative hLeb).
  have [hx|hxn] := eqVneq (fine (Leb (bad i))) 0.
    by rewrite hx mulr0 ltr0n expn_gt0.
  have hxp : (0 < Leb (bad i))%E.
    by rewrite hbf lte_fin lt_neqAle eq_sym hxn hx0.
  have hr0 := measure_nonnegative (hrho i) setT.
  have [hinf|hfin] := eqVneq (rho i setT) +oo%E.
    have hKoo : K i = +oo%E.
      rewrite /K hinf muleC gt0_mulye // lte_fin ltr0n muln_gt0 bin_gt0.
      by rewrite hmn andbT; exact: hk0 i.
    have hb0 : bad i = set0.
      apply/seteqP; split=> a // [y [_ hy]]; move: hy.
      by rewrite /= hKoo ltNge leey.
    by move: hxp; rewrite hb0 (measure_empty hLeb) ltxx.
  have [r er] : exists r : R, rho i setT = r%:E.
    by exists (fine (rho i setT)); rewrite fineK // ge0_fin_numE // ltey.
  have hr : 0 <= r by rewrite -lee_fin -er.
  have hnn : measure_almost_everywhere Leb
      (partial_extended_nonnegative_locus (ext A (total (G i)))).
    rewrite /measure_almost_everywhere.
    have -> : ~` partial_extended_nonnegative_locus (ext A (total (G i))) =
        set0.
      apply/seteqP; split=> a // ha; apply: ha.
      case: (pselect (A a))=> ha.
        exists (G i a); split; last exact: (hG i a).2.
        by apply/partial_function_zero_extension_graph; left.
      exists 0%E; split=> //.
      by apply/partial_function_zero_extension_graph; right.
    exact: (measure_empty hLeb).
  have ht : 0 <= (k * 'C(n, m i))%:R * r by rewrite mulr_ge0 ?ler0n.
  have hphi a : bad i a -> exists y,
      partial_function_graph (ext A (total (G i))) a y /\
      ((((k * 'C(n, m i))%:R * r)%:E < y)%E).
    move=> [y [hy hKy]]; exists y; split=> //.
    by move: hKy; rewrite /= /K er -EFinM.
  have hst := measure_threshold_strict_integral hLeb hbm hxp hboo ht hphi
    hnn (h1 i).
  rewrite er hA2 hbf -!EFinM lte_fin natrM in hst.
  have e1 : k%:R * 'C(n, m i)%:R * r * fine (Leb (bad i)) =
      ('C(n, m i)%:R * r) * (k%:R * fine (Leb (bad i))) :> R by ring.
  rewrite e1 in hst.
  have [hc0|hcn] := eqVneq ('C(n, m i)%:R * r) 0.
    by move: hst; rewrite hc0 !mul0r ltxx.
  have hcp : 0 < 'C(n, m i)%:R * r.
    by rewrite lt_neqAle eq_sym hcn mulr_ge0 ?ler0n.
  by rewrite -(ltr_pM2l hcp).
pose S := [set a | A a /\ forall i, exists2 v,
    is_measure_integral (rho i) (total (fun w => f (m i) (a + w))) v &
    (v <= (k * 'C(n, m i))%:R%:E * rho i setT)%E].
rewrite lt0e (measure_nonnegative hLeb) andbT.
apply/negP=> /eqP hS0.
have hcov : A `<=` S `|` \bigcup_(i in [set i | i \in index_enum 'I_k])
    bad i.
  move=> a ha; case: (pselect (S a))=> hSa; [by left|right].
  have [i hi] : exists i, ~ (exists2 v,
      is_measure_integral (rho i) (g i a) v & (v <= K i)%E).
    apply: contrapT=> hn; apply: hSa; split=> // i.
    by apply: contrapT=> h; apply: hn; exists i.
  exists i; first by rewrite /= mem_index_enum.
  exists (G i a); split.
    by apply/partial_function_zero_extension_graph; left.
  rewrite /= ltNge; apply/negP=> hle; apply: hi; exists (G i a)=> //.
  exact: (hG i a).1.
have hle1 := measure_binary_cover hLeb hcov.
have hle2 := measure_finite_union_le hLeb
  (@subset_refl _ (\bigcup_(i in [set i | i \in index_enum 'I_k]) bad i)).
rewrite hS0 add0e in hle1.
have hlt : (\sum_(i <- index_enum 'I_k) Leb (bad i) < Leb A)%E.
  rewrite (eq_bigr _ (fun i _ => hbf i)) sumEFin hA2 lte_fin.
  have [k0|kpos] := posnP k.
    case: (index_enum 'I_k)=> [|i s]; first by rewrite big_nil ltr0n expn_gt0.
    by have := leq_trans (ltn_ord i) (eq_leq k0); rewrite ltn0.
  apply: (@lt_le_trans _ _ (\sum_(i <- index_enum 'I_k)
      ((2 ^+ n)%:R / k%:R))).
    apply: ltr_sum.
      by apply/hasP; exists (Ordinal kpos)=> //; exact: mem_index_enum.
    by move=> i _; rewrite ltr_pdivlMr ?ltr0n // mulrC; exact: hbad.
  rewrite sumr_const card_ord -[_ *+ k]mulr_natr divfK //.
  by rewrite pnatr_eq0 -lt0n.
have := le_trans hle1 hle2.
by rewrite leNgt hlt.
Qed.

End RetractionIntegral.
