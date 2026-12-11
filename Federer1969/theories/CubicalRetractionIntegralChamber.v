(** Federer (1969), 4.2.7, printed p. 405, first computation in the
    proof: for 0 <= m <= n,
      int_B (u_m)^(-m) dL^n = 1/[m! (n-m)!],
    where B = {x : 0 <= x_1 <= ... <= x_n <= 1} is the chamber of 4.2.6,
    p. 403, and u_m(x) = x_(m+1) for x in B. Federer integrates last
    over t = x_(m+1), with the section volumes t^m/m! and
    (1-t)^(n-1-m)/(n-1-m)!. Here, for 0 <= m < n, R^n is identified
    with R^m x R^(n-m) (2.6.5, p. 120), and Fubini's theorem (2.6.2(4),
    p. 115) integrates first over y in R^m: for w in the chamber of
    R^(n-m) with w_1 > 0 the section {y : (y,w) in B} is w_1 times the
    chamber of R^m, of measure w_1^m/m! (2.7.16, p. 135), so that the
    inner integral equals 1/m!; the chamber points w with w_1 = 0 form
    an L^(n-m) null set. The case m = n reduces to L^n(B) = 1/n!,
    because u_n = 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric FiniteCoordinates ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialZeroExtension PartialProductSections PartialExtendedOrderLoci
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableZeroExtension MeasurableGraphEquivalence
  MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureNonnegativeIntegral MeasureConullZeroIntegral
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasurePushforward
  MeasureBijectionUP MeasureBijectionIntegralTransport ProductMeasure
  ProductFunctionFubini ParameterizedIntegralUP ParameterizedIntegral
  CountablyMeasurableUP CountablyMeasurableFunctions
  CountablyMeasurableNullModification CountableBorelProduct
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanLebesgueLinear EuclideanLebesgueHaar EuclideanLinearMaps
  EuclideanBlockCoordinates EuclideanBlockMeasure TopologicalBorel
  TopologicalProductMaps CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionIntegralWeight CubicalRetractionIntegralSimplex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChamberIntegral.
Variable R : realType.
Local Notation E k := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation Leb k := (@euclidean_lebesgue_measure R k).
Local Notation hLeb k := (euclidean_lebesgue_is_measure R k).
Local Notation B k := (@cubical_chamber R k).
Local Notation f k := (@cubical_weight_power R k).
Local Notation bjoin := (@euclidean_block_join R _ _).
Local Notation bsplit := (@euclidean_block_split R _ _).
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).
Local Notation total := partial_function_total.

(** Local: the identity map is continuous. *)
Let id_continuous (T : topologicalType) : continuous (@id T).
Proof. by move=> x; exact: cvg_id. Qed.

(** Local: open sets are L^k measurable (2.2.3, p. 60, and 2.7.16,
    p. 135). *)
Let open_measurable k (U : set (E k)) :
  open U -> measure_measurable (Leb k) U.
Proof.
by move=> hU; apply: euclidean_borel_measurable; exact: open_borel_set.
Qed.

(** Source for [cubical_block_chamber]: for w in the chamber of R^(l+1)
    with w_1 > 0, the point (y,w) of R^(m+l+1) lies in the chamber if
    and only if y/w_1 lies in the chamber of R^m; the sections of B in
    Federer 4.2.7, p. 405. *)
Lemma cubical_block_chamber m l (y : E m) (w : E l.+1) :
  B l.+1 w -> 0 < w ord0 ->
  B (m + l.+1) (bjoin (y, w)) <-> B m [ffun i => (w ord0)^-1 * y i].
Proof.
move=> [hw1 hw2] hw0; have hwi : 0 < (w ord0)^-1 by rewrite invr_gt0.
split.
  move=> [hx1 hx2]; split=> [i|i j hij]; rewrite !ffunE.
    have := hx1 (lshift l.+1 i); rewrite euclidean_block_join_left /=.
    move=> /andP [h0 _]; have hyw : y i <= w ord0.
      have := hx2 (lshift l.+1 i) (rshift m ord0).
      rewrite euclidean_block_join_left euclidean_block_join_right /=.
      by apply; rewrite addn0 ltnW.
    apply/andP; split; first by rewrite mulr_ge0 // ltW.
    by rewrite mulrC ler_pdivrMr // mul1r.
  rewrite ler_pM2l //.
  have := hx2 (lshift l.+1 i) (lshift l.+1 j) hij.
  by rewrite !euclidean_block_join_left.
move=> [hy1 hy2].
have hy (i : 'I_m) : 0 <= y i <= w ord0.
  have := hy1 i; rewrite ffunE=> /andP [h0 h1]; apply/andP; split.
    by rewrite -(pmulr_rge0 _ hwi).
  by rewrite -(ler_pM2l hwi) mulVf ?gt_eqF.
have hw01 : w ord0 <= 1 by have /andP [] := hw1 ord0.
split=> [i|i j].
  case: (split_ordP i)=> i' ->.
    rewrite euclidean_block_join_left /=; have /andP [h0 h1] := hy i'.
    by rewrite h0 (le_trans h1 hw01).
  by rewrite euclidean_block_join_right /=; exact: hw1.
case: (split_ordP i)=> i' ->; case: (split_ordP j)=> j' ->;
  rewrite ?euclidean_block_join_left ?euclidean_block_join_right /= => hij.
- by have := hy2 i' j' hij; rewrite !ffunE ler_pM2l.
- have /andP [_ h] := hy i'; apply: (le_trans h); exact: hw2.
- by rewrite leqNgt (ltn_addr _ (ltn_ord j')) in hij.
- by apply: hw2; rewrite -(leq_add2l m).
Qed.

(** Source for [cubical_block_chamber_right]: the second block of a
    point of the chamber of R^(m+l) lies in the chamber of R^l; supporting
    Federer 4.2.7, p. 405. *)
Lemma cubical_block_chamber_right m l (y : E m) (w : E l) :
  B (m + l) (bjoin (y, w)) -> B l w.
Proof.
move=> [hx1 hx2]; split=> [i|i j hij].
  by have := hx1 (rshift m i); rewrite euclidean_block_join_right.
have := hx2 (rshift m i) (rshift m j).
by rewrite !euclidean_block_join_right /= leq_add2l; apply.
Qed.

(** Source for [cubical_block_section_measure]: the section
    {y : (y,w) in B} has L^m measure w_1^m/m!, by 2.7.16, p. 135, and
    L^m(B) = 1/m!; Federer 4.2.7, p. 405. *)
Lemma cubical_block_section_measure m l (w : E l.+1) :
  B l.+1 w -> 0 < w ord0 ->
  Leb m [set y | B (m + l.+1) (bjoin (y, w))] =
    ((w ord0) ^+ m * (m`!)%:R^-1)%:E.
Proof.
move=> hw hw0.
have hc : forall i : 'I_m, 0 < (fun _ => (w ord0)^-1) i.
  by move=> i; rewrite invr_gt0.
have -> : [set y : E m | B (m + l.+1) (bjoin (y, w))] =
    (euclidean_diagonal_map (fun _ : 'I_m => (w ord0)^-1) : E m -> E m)
      @^-1` B m.
  apply/seteqP; split=> y /= hy.
    exact: (cubical_block_chamber y hw hw0).1 hy.
  exact: (cubical_block_chamber y hw hw0).2 hy.
rewrite (euclidean_diagonal_pushforward hc) cubical_chamber_measure.
by rewrite prodr_const card_ord exprVn invrK EFinM.
Qed.

(** Source for [cubical_chamber_block_integral]: the integral of
    u_m^(-m) over the chamber of R^(m+l+1) equals 1/[m! (l+1)!], Federer
    4.2.7, p. 405, by Fubini's theorem 2.6.2(4), p. 115, on
    R^m x R^(l+1) (2.6.5, p. 120). *)
Lemma cubical_chamber_block_integral m l :
  is_measure_subset_integral (Leb (m + l.+1)) (B (m + l.+1))
    (total (f (m + l.+1) m)) ((m`! * l.+1`!)%:R^-1)%:E.
Proof.
have hk : (rshift m (@ord0 l) : nat) = m by rewrite /= addn0.
have hfx (x : E (m + l.+1)) : B _ x -> f (m + l.+1) m x =
    if x (rshift m ord0) == 0 then +oo%E
    else ((x (rshift m ord0)) ^- m)%:E.
  by move=> hx; have := cubical_weight_power_chamber (rshift m ord0) hx;
    rewrite hk.
have hBN : measure_measurable (Leb (m + l.+1)) (B (m + l.+1)) :=
  @cubical_chamber_measurable R (m + l.+1).
pose g := ext (B (m + l.+1)) (total (f (m + l.+1) m)).
have hgm : is_measure_measurable_function (Leb (m + l.+1)) g.
  apply: (measurable_zero_extension (hLeb _) _ hBN).
  exact: (cubical_weight_power_measurable (hLeb _) m (@open_measurable _)
    (@id_continuous _)).
have hgp : measure_almost_everywhere (Leb (m + l.+1))
    (partial_extended_nonnegative_locus g).
  rewrite /measure_almost_everywhere.
  have -> : ~` partial_extended_nonnegative_locus g = set0.
    apply/seteqP; split=> x // hx; apply: hx.
    case: (pselect (B (m + l.+1) x))=> hx.
      exists (f (m + l.+1) m x); split; last exact: cubical_weight_power_ge0.
      by apply/partial_function_zero_extension_graph; left.
    exists 0%E; split=> //.
    by apply/partial_function_zero_extension_graph; right.
  exact: (measure_empty (hLeb _)).
have [I hI] : exists I, is_measure_integral (Leb (m + l.+1)) g I.
  eexists.
  exact: (nonnegative_measurable_function_integral (hLeb _) hgm hgp).1.
pose P := product_measure (hLeb m) (hLeb l.+1).
have hP : is_measure P := product_measure_is_measure (hLeb m) (hLeb l.+1).
have hbij : is_measure_bijection (Leb (m + l.+1)) P bsplit bjoin.
  constructor; [exact: euclidean_block_splitK |
    exact: euclidean_block_joinK |].
  exact: euclidean_block_measure.
pose H := partial_function_precompose bjoin g.
have hHg x z : partial_function_graph g x z <->
    partial_function_graph (partial_function_precompose bsplit H) x z.
  by rewrite /= euclidean_block_splitK.
have hHI : is_measure_integral P H I.
  apply/(measure_bijection_integral_iff (hLeb _) hbij).
  exact: (measure_integral_graph_equivalent hHg hI).
have hHm : is_measure_measurable_function P H.
  apply/(measure_bijection_measurable_iff hbij).
  exact: (measurable_function_graph_equivalent hHg hgm).
have hPc : measure_countably_measurable P setT.
  have [_ [_ h]] := countable_borel_product_background (hLeb m)
    (hLeb l.+1) (euclidean_countable_open_base R m)
    (euclidean_countable_open_base R l.+1)
    (euclidean_lebesgue_borel_regular R m)
    (euclidean_lebesgue_borel_regular R l.+1)
    (euclidean_lebesgue_countably_measurable R m)
    (euclidean_lebesgue_countably_measurable R l.+1).
  exact: h.
have hHc := countably_measurable_function_on_countable_source hP
  (@extended_real_zero_closed R) hPc hHm.
have hfub := (product_function_fubini hHI hHc).2.
have hBl : measure_measurable (Leb l.+1) (B l.+1) :=
  @cubical_chamber_measurable R l.+1.
have hc0 : (0 <= ((m`!)%:R^-1)%:E :> \bar R)%E.
  by rewrite lee_fin invr_ge0.
have hV := measure_nonnegative_constant_subset_integral (hLeb _) hBl hc0.
have hae : measure_almost_equal (Leb l.+1)
    (parameterized_integral (Leb m) (partial_product_horizontal_section H))
    (ext (B l.+1) (total (fun _ : E l.+1 => ((m`!)%:R^-1)%:E))).
  pose a0 : 'I_l.+1 -> R := fun _ => 0.
  pose b0 : 'I_l.+1 -> R := fun i => if i == ord0 then 0 else 1.
  have hab : forall i, a0 i <= b0 i.
    by move=> i; rewrite /a0 /b0; case: ifP.
  have hbox := euclidean_closed_box hab.
  rewrite big_ord_recl /a0 /b0 eqxx subrr mul0r in hbox.
  apply: (measure_null_subset (hLeb _) _ hbox)=> w hnag.
  have [hw|hw] := pselect (B l.+1 w); last first.
    exfalso; apply: hnag; exists 0%E; split; last first.
      by apply/partial_function_zero_extension_graph; right.
    apply/parameterized_integral_specification.
    apply: (measure_almost_zero_integral (hLeb m)).
    have -> : [set y | partial_function_graph
        (partial_product_horizontal_section H w) y 0%E] = setT.
      apply/seteqP; split=> y // _ /=.
      apply/partial_function_zero_extension_graph; right; split=> //.
      by move/cubical_block_chamber_right.
    exact: (measure_almost_everywhere_true (hLeb m)).
  have [hw0|hw0] := eqVneq (w ord0) 0.
    move=> i; have /andP [h0 h1] := hw.1 i; rewrite /a0 /b0 h0 /=.
    by case: eqP=> [->|_]; rewrite ?hw0.
  have hwp : 0 < w ord0 by rewrite lt_def hw0; have /andP [] := hw.1 ord0.
  exfalso; apply: hnag; exists ((m`!)%:R^-1)%:E; split; last first.
    by apply/partial_function_zero_extension_graph; left.
  apply/parameterized_integral_specification.
  have hS : measure_measurable (Leb m)
      [set y : E m | B (m + l.+1) (bjoin (y, w))].
    apply: euclidean_borel_measurable; apply: closed_borel_set.
    have hp : continuous (fun y : E m => (y, w)).
      apply: topological_pair_continuous=> y; first exact: cvg_id.
      exact: cst_continuous.
    have hj : continuous (fun y : E m => bjoin (y, w)).
      move=> y; exact: (continuous_comp (hp y)
        (@euclidean_block_join_continuous R m l.+1 _)).
    exact: (preimage_closed (fun y _ => hj y)
      (@cubical_chamber_closed R (m + l.+1))).
  have hcw : (0 <= ((w ord0) ^- m)%:E :> \bar R)%E.
    by rewrite lee_fin invr_ge0 exprn_ge0 // ltW.
  have hint := measure_nonnegative_constant_subset_integral
    (hLeb m) hS hcw.
  rewrite (cubical_block_section_measure m hw hwp) -EFinM mulrA mulVf
    ?mul1r ?expf_neq0 // in hint.
  apply: (measure_integral_graph_equivalent _ hint)=> y z.
  rewrite /= /g !partial_function_zero_extension_graph /=.
  case: (pselect (B (m + l.+1) (bjoin (y, w))))=> hb; last by tauto.
  rewrite hfx // euclidean_block_join_right /= (negbTE hw0).
  by tauto.
have hVI := measure_integral_almost_equal (hLeb _) hfub hae.
rewrite -(measure_integral_unique hV hVI) cubical_chamber_measure in hI.
by rewrite -EFinM -invfM -natrM in hI.
Qed.

(** Source for [cubical_chamber_weight_integral]: the first equation
    of the proof of Federer 4.2.7, p. 405: for 0 <= m <= n,
    int_B (u_m)^(-m) dL^n = 1/[m! (n-m)!]; for m = n the integrand is 1,
    because u_n = 1 (4.2.6, p. 403), and L^n(B) = 1/n!. *)
Theorem cubical_chamber_weight_integral n m : (m <= n)%N ->
  is_measure_subset_integral (Leb n) (B n) (total (f n m))
    ((m`! * (n - m)`!)%:R^-1)%:E.
Proof.
move=> hmn.
have [hmn'|hmn'] := ltnP m n; last first.
  have em : m = n by apply/eqP; rewrite eqn_leq hmn hmn'.
  subst m; have -> : f n n = fun _ => 1%:E.
    apply: funext=> x.
    rewrite /cubical_weight_power /cubical_retraction_weight ltnn.
    by rewrite oner_eq0 expr1n invr1.
  have := measure_nonnegative_constant_subset_integral (hLeb n)
    (@cubical_chamber_measurable R n) (@lee01 R).
  by rewrite cubical_chamber_measure mul1e subnn fact0 muln1.
have [l hl] : exists l, n = (m + l.+1)%N.
  exists (n - m).-1; rewrite prednK ?subn_gt0 //.
  by rewrite subnKC // ltnW.
subst n; rewrite addKn.
exact: cubical_chamber_block_integral.
Qed.

End ChamberIntegral.
