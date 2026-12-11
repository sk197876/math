(** Giusti (2003), Lemma 3.3, equations (3.13), pp. 90–91, for
    continuous functions compactly supported on their reduced coordinate
    spaces. This is the form used for the integrals of the compactly
    supported first derivatives in Theorem 3.7. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  TopologicalProductMaps EuclideanCoordinateSplit EuclideanHeadSectionIntegral EuclideanLebesgueDimensions FiniteCoordinates
  LebesgueScalarMeasure MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP BorelRegularMeasureUP BorelFunctionBasic SobolevTaylorMeasurability
  MeasureAlmostUP RadialHolderExtensionPolar CountablyMeasurableUP CountablyMeasurableProduct
  CountablyMeasurableFunctions CountablyMeasurableNullModification ExtendedRealOrderTopology PartialFunctionBasic
  ProductMeasure CompactSupportFunctionUP CompactSupportFunctionLattice RealPower RealPowerContinuity
  RealNormUP NormMetric TotalScalarLpUP RealMetricBackground LocalUniquenessExample
  MeasurePushforward PushforwardMeasurableFunctions MeasurableGraphEquivalence PartialFunctionPrecomposition.
From Giusti2003 Require Import SobolevOmittedCoordinate SobolevCompactCoordinateIntegral
  SobolevGagliardoCartesian SobolevGagliardoHolderStep.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevGagliardo.
Variable R : realType.
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation hLeb n := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation K T := (@compactly_supported_continuous_functions R T).
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation omit d i x := (@giusti_3_3_omit_coordinate R d i x).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation RT := (real_line_metric R).

Lemma giusti_3_3_compact_positive_power (T : topologicalType) (f : T -> R) p :
  K T f -> (forall x, 0 <= f x) -> 0 < p -> K T (fun x => real_power (f x) p).
Proof.
move=> [hF hK] hn hp; split.
- exact: (@real_power_continuous_comp R T f p hF hn hp).
apply: (@real_function_compact_support_in_closed_set R T _ (real_function_support f))=> //.
- exact: real_function_support_closed.
by move=> x hx; rewrite (real_function_zero_off_support hx) real_power_zero_base ?gt_eqF.
Qed.

Local Lemma giusti_3_3_finite_product_continuous (T : topologicalType) n (f : 'I_n -> T -> R) :
  (forall i, continuous (f i : T -> R^o)) -> continuous (fun x : T => (\prod_(i < n) f i x : R^o)).
Proof.
elim: n f=> [|n ih] f hF.
- have e : (fun x : T => (\prod_(i < 0) f i x : R^o)) = fun _ : T => (1:R^o).
    by apply: funext=> x; rewrite big_ord0.
  by rewrite e; exact: cst_continuous.
have e : (fun x : T => (\prod_(i < n.+1) f i x : R^o)) =
  fun x : T => (f ord0 x*\prod_(i < n) f (lift ord0 i) x : R^o).
  by apply: funext=> x; rewrite big_ord_recl.
rewrite e.
have h := @ih (fun i => f (lift ord0 i)) (fun i => hF (lift ord0 i)).
have hPair : continuous (fun x : T => (f ord0 x, \prod_(i < n) f (lift ord0 i) x) :
  [the topologicalType of (R^o * R^o)%type]).
  exact: (@topological_pair_continuous T R^o R^o _ _ (hF ord0) h).
have hMul : continuous (fun z : (R^o * R^o)%type => (z.1*z.2 : R^o)) := mul_continuous.
move=> x; exact: (continuous_comp (hPair x) (hMul (f ord0 x, \prod_(i < n) f (lift ord0 i) x))).
Qed.

Theorem giusti_3_3_gagliardo_compact n (f : 'I_n.+2 -> E n.+1 -> R) (a : 'I_n.+2 -> R) :
  (forall i, K (E n.+1) (f i)) -> (forall i x, 0 <= f i x) ->
  (forall i, I (Leb n.+1) (fun x => real_power (f i x) (n.+1)%:R) (a i)) ->
  exists b, I (Leb n.+2) (fun x => \prod_(i < n.+2) f i (omit n.+1 i x)) b /\
    0 <= b <= \prod_(i < n.+2) real_power (a i) ((n.+1)%:R)^-1.
Proof.
elim: n f a=> [|n ih] f a hF hf hI.
- have h0 i : I (Leb 1) (f i) (a i).
    have he : (fun x => real_power (f i x) 1) = f i.
      by apply: funext=> x; rewrite real_power_one_exponent.
    by move: (hI i); rewrite ?natr1 he.
  have ha i : 0 <= a i.
    by move: (@total_integral_nonnegative R (E 1) (Leb 1) _ _ (hLeb 1) (hf i) (h0 i)); rewrite lee_fin.
  exists (\prod_(i < 2) a i); split; first exact: giusti_3_3_two_factors h0.
  have he : (\prod_(i < 2) a i) = \prod_(i < 2) real_power (a i) ((1%N)%:R)^-1.
    by apply: eq_bigr=> i _; rewrite ?natr1 invr1 real_power_one_exponent.
  rewrite -he lexx andbT; by apply: prodr_ge0.
pose m := n.+2.
pose p : R := m%:R.
pose s : R := (n.+1)%:R.
pose join := @euclidean_join R m.
pose f0 := f ord0.
pose f1 (i : 'I_m) (z : E m * R) := f (lift ord0 i) (@euclidean_join R n.+1 (omit n.+1 i z.1,z.2)).
pose a1 i := a (lift ord0 i).
have hp : 0 < p by rewrite /p /m ltr0n.
have hs : 0 < s by rewrite /s ltr0n.
have hMarginal i : exists B : E n.+1 -> R, K (E n.+1) B /\
    (forall x, I L1 (fun t => real_power (f (lift ord0 i) (@euclidean_join R n.+1 (x,t))) p) (B x)) /\
    I (Leb n.+1) B (a1 i).
  have hK := @giusti_3_3_compact_positive_power (E m) (f (lift ord0 i)) p (hF _) (hf _) hp.
  have [B [hBK [hB hSum]]] := @giusti_3_3_compact_head_integral R n.+1 _ hK.
  exists B; split=> //; split=> //.
  exact: hSum _ (hI (lift ord0 i)).
have [B hB] := choice hMarginal.
have hB0 i x : 0 <= B i x.
  have h := @total_integral_nonnegative R R L1 _ _ hL1 (fun t => real_power_nonnegative _ p) ((hB i).2.1 x).
  by move: h; rewrite lee_fin.
pose g i x := real_power (B i x) s^-1.
have hg i x : 0 <= g i x := real_power_nonnegative _ _.
have hgK i : K (E n.+1) (g i).
  exact: (@giusti_3_3_compact_positive_power (E n.+1) (B i) s^-1 (hB i).1 (hB0 i)
    ltac:(by rewrite invr_gt0)).
have hgI i : I (Leb n.+1) (fun x => real_power (g i x) s) (a1 i).
  have e : (fun x => real_power (g i x) s) = B i.
    by apply: funext=> x; rewrite /g real_power_positive_iterate ?hB0 ?invr_gt0 // mulVf ?gt_eqF // real_power_one_exponent.
  by rewrite e; exact: (hB i).2.2.
have [aG [hG /andP[_ hGbound]]] := ih g a1 hgK hg hgI.
pose F (z : E m * R) := f0 z.1*\prod_(i < m) f1 i z.
pose rho := product_measure (hLeb m) hL1.
have hMF i : continuous (f1 i : (E m * R^o)%type -> R^o).
  move=> z; apply: (@continuous_comp [the topologicalType of (E m * R^o)%type] (E m) R^o
      (fun z => @euclidean_join R n.+1 (omit n.+1 i z.1,z.2)) (f (lift ord0 i)) z).
  - apply: (@continuous_comp [the topologicalType of (E m * R^o)%type]
      [the topologicalType of (E n.+1 * R^o)%type] (E m)
      (fun z => (omit n.+1 i z.1,z.2)) (@euclidean_join R n.+1) z).
    + apply: topological_pair_continuous; last exact: second_projection_continuous.
      move=> y; apply: (@continuous_comp
        [the topologicalType of (E m * R^o)%type] (E m) (E n.+1)
        (@fst (E m) R^o) (fun x => omit n.+1 i x) y).
      * exact: first_projection_continuous.
      exact: (@giusti_3_3_omit_coordinate_continuous R n.+1 i).
    exact: euclidean_join_continuous.
  exact: (hF _).1.
have hF0C : continuous (f0 : E m -> R^o) := (hF ord0).1.
have hFC : continuous (F : (E m * R^o)%type -> R^o).
  have hProd := @giusti_3_3_finite_product_continuous [the topologicalType of (E m * R^o)%type] m f1 hMF.
  have hFirst : continuous (fun z : (E m * R^o)%type => (f0 z.1 : R^o)).
    move=> z; apply: (@continuous_comp
      [the topologicalType of (E m * R^o)%type] (E m) R^o (@fst (E m) R^o) f0 z).
    - exact: first_projection_continuous.
    exact: hF0C.
  have hPair : continuous (fun z : (E m * R^o)%type => (f0 z.1, \prod_(i < m) f1 i z) :
    [the topologicalType of (R^o * R^o)%type]).
    exact: (@topological_pair_continuous [the topologicalType of (E m * R^o)%type]
      R^o R^o _ _ hFirst hProd).
  have hMul : continuous (fun z : (R^o * R^o)%type => (z.1*z.2 : R^o)) := mul_continuous.
  move=> z; exact: (continuous_comp (hPair z) (hMul (f0 z.1, \prod_(i < m) f1 i z))).
have hFM : is_countably_measure_measurable_function rho (0%E : extended_real_line R) (real_total_integrand F).
  have hRho := product_measure_is_measure (hLeb m) hL1.
  apply: (@countably_measurable_function_on_countable_source R (E m * R)%type _ rho hRho _ _ (@extended_real_zero_closed R)).
  - exact: (@product_whole_countably_measurable R (E m) R (Leb m) L1 (hLeb m) hL1
      (@euclidean_lebesgue_countably_measurable R m) (@lebesgue_scalar_countably_measurable R)).
  rewrite /rho -euclidean_head_split_measure.
  apply: (@pushforward_function_measurable_from_composition R (E m.+1) (E m * R)%type _
    (Leb m.+1) (@euclidean_split R m) (real_total_integrand F)).
  apply: (@measurable_function_graph_equivalent R (E m.+1) _ (Leb m.+1)
    (real_total_integrand (fun x => F (@euclidean_split R m x))) _ (fun x z => iff_refl _)).
  apply: (@sobolev_borel_scalar_integrand_measurable R (E m.+1) (Leb m.+1) (hLeb m.+1)
    (@borel_regular_borel_measurable R (E m.+1) (Leb m.+1) (hLeb m.+1) (@euclidean_lebesgue_borel_regular R m.+1))).
  apply: continuous_borel_function=> x.
  exact: (continuous_comp (@euclidean_split_continuous R m x) (hFC (@euclidean_split R m x))).
have hScalarMeas i x : @is_measure_measurable_function R R ST L1 (total_scalar_function (fun t => f1 i (x,t))).
  apply: (@sobolev_borel_total_measurable R R^o ST L1 hL1
    (@borel_regular_borel_measurable R R^o L1 hL1 (@lebesgue_scalar_borel_regular R))).
  apply: continuous_borel_function=> t.
  have ht : continuous (fun t : R^o => (x,t) : [the topologicalType of (E m * R^o)%type]).
    by apply: topological_pair_continuous; [exact: cst_continuous | move=> y; exact: cvg_id].
  exact: (continuous_comp (continuous_comp (ht t) (hMF i (x,t))) (@scalar_line_to_norm_continuous R (f1 i (x,t)))).
have hBaseMeas (u : E m -> R) (hu : continuous (u : E m -> R^o)) :
    @is_measure_measurable_function R (E m) ST (Leb m) (total_scalar_function u).
  apply: (@sobolev_borel_total_measurable R (E m) ST (Leb m) (hLeb m)
    (@borel_regular_borel_measurable R (E m) (Leb m) (hLeb m) (@euclidean_lebesgue_borel_regular R m))).
  apply: continuous_borel_function=> x.
  exact: (continuous_comp (hu x) (@scalar_line_to_norm_continuous R (u x))).
have hBM i : @is_measure_measurable_function R (E m) ST (Leb m) (total_scalar_function (fun x => B i (omit n.+1 i x))).
  apply: hBaseMeas=> x.
  exact: (continuous_comp (@giusti_3_3_omit_coordinate_continuous R n.+1 i x) ((hB i).1.1 _)).
have hA1 i : 0 <= a1 i.
  by move: (@total_integral_nonnegative R (E n.+1) (Leb n.+1) _ _ (hLeb n.+1) (hB0 i) (hB i).2.2); rewrite lee_fin.
have [d [hD /andP[hD0 hDbnd]]] := @giusti_3_3_gagliardo_holder_induction_step R (E m) R (Leb m) L1 (hLeb m) hL1 n
  f0 f1 (fun i x => B i (omit n.+1 i x)) (a ord0) aG a1 (hf ord0) (hBaseMeas _ hF0C) (hI ord0)
  (fun i z => hf (lift ord0 i) _) hScalarMeas (fun i x => (hB i).2.1 (omit n.+1 i x)) hBM hG hGbound hA1 hFM.
exists d; split.
- have h := @giusti_3_3_head_product_to_euclidean R m F d hD.
  apply: (@measure_integral_graph_equivalent R (E m.+1) (Leb m.+1) _ _ _ _ h)=> x z.
  rewrite !real_total_integrand_graph.
  have e : F (@euclidean_split R m x) = \prod_(i < m.+1) f i (omit m i x).
    rewrite -{2}(@euclidean_splitK R m x) big_ord_recl /F /f0 giusti_3_3_omit_head_join.
    congr (_ * _); apply: eq_bigr=> i _.
    by rewrite giusti_3_3_omit_tail_join.
  by rewrite e.
by rewrite big_ord_recl; apply/andP; split.
Qed.
End SobolevGagliardo.
