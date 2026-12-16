(** Kolasiński, Lemma 9.17, equation (dg:sheets). Sum the
    distinct sheet energy bounds with their multiplicities,
    and use domination by the comparison-cylinder varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import NaturalPairing ExtendedRealOrderTopology CountableOrderIntervals MeasureUP MeasureBasic MeasureSplit MeasureSum
  CountablyMeasurableUP CountablyMeasurableBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasurableFunctionUP MeasureAlmostBasic PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP MeasureNonnegativeIntegral
  RealTotalCharacteristicBounds
  NonnegativeSum NonnegativeSumSupport NonnegativeSumProduct NonnegativeSumScale.
From Allard Require Import AllardRectifiableSeriesIntegral.
From MK2 Require Import ComparisonDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetEnergySeries.
Variables (R : realType) (X : choiceType) (m : nat).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Variables (V : set X -> \bar R) (sheet : J -> set X -> \bar R) (tilt : X -> R).
Variables (energy mass : J -> R) (v : R).
Local Notation W := (fun A => nonnegative_sum setT (fun j => sheet j A)).
Local Notation total := (nonnegative_sum setT (fun j => (energy j)%:E)).
Local Notation f := (real_total_integrand tilt).
Local Notation F := (partial_function_total (fun x => (tilt x)%:E : extended_real_line R)).

Theorem mk2_9_17_sheet_energy_series_le_varifold_tilt :
  is_measure V -> (V setT < +oo)%E -> (forall j, is_measure (sheet j)) ->
  (forall A, (W A <= V A)%E) -> (forall x, 0 <= tilt x) ->
  (forall j, is_measure_integral (sheet j) f (mass j)%:E) -> is_measure_integral V f v%:E ->
  (forall j, 0 <= energy j <= 2 * m%:R*mass j) ->
  exists e : R, 0 <= e /\ total=e%:E /\ e <= 2 * m%:R*v.
Proof.
move=> measure_V finite_V measures dominated tilt0 sheet_integrals int_V bounds.
have measure_W := @measure_sum_is_measure R X J setT sheet W (fun j _ => measures j) (fun _ => erefl _).
have [pair [unpair [pairK unpairK]]] := natural_pairing_exists.
pose encode (j : J) := pair (pair j.1,j.2).
pose decode (i : nat) : J := (unpair (unpair i).1, (unpair i).2).
have encodeK : cancel encode decode by move=> [[i j] k]; rewrite /encode /decode /= !pairK.
have decodeK : cancel decode encode.
  move=> i; rewrite /decode /encode /= unpairK.
  by case: (unpair i) (unpairK i).
have image : encode @` setT = (setT : set nat).
  apply/seteqP; split=> i; first by [].
  by move=> _; exists (decode i); last rewrite decodeK.
have reindex (a : J -> \bar R) : (forall j, (0 <= a j)%E) ->
    nonnegative_sum setT (fun i : nat => a (decode i))=nonnegative_sum setT a.
  move=> a0.
  have injective_encode : injective encode := can_inj encodeK.
  have summation := @nonnegative_sum_injective_image R J _ setT encode (fun i : nat => a (decode i))
    (fun i j _ _ same => @injective_encode i j same) (fun j _ => a0 (decode (encode j))).
  rewrite image in summation; rewrite summation.
  by apply: nonnegative_sum_ext=> j _; rewrite encodeK.
have real_to_extended : forall mu a, is_measure_integral mu f a -> is_measure_integral mu F a.
  by move=> mu a h; apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite real_total_integrand_graph.
have ext_sheet j := real_to_extended _ _ (sheet_integrals j).
have measured_W : is_measure_measurable_function W F.
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true measure_W.
  move=> O open_O.
  apply: (@measure_sum_measurable R X J setT sheet W _ (fun j _ => measures j) (fun _ => erefl _)).
  by move=> j _; exact: (measurable_function_open_preimage (ext_sheet j).1 open_O).
have series A : W A = nonnegative_sum setT (fun i : nat => ((1:R)%:E*sheet (decode i) A)%E).
  rewrite -(reindex (fun j => sheet j A) (fun j => measure_nonnegative (measures j) A)).
  by apply: nonnegative_sum_ext=> i _; rewrite mul1e.
have ext_W := @allard_rectifiable_series_integral R X W (fun i => sheet (decode i)) (fun _ => 1)
  (fun x => (tilt x)%:E) (fun i => (mass (decode i))%:E) measure_W (fun i => measures (decode i))
  (fun _ => ler01) series measured_W (fun x => ltac:(rewrite lee_fin; exact: tilt0 x))
  (fun i => ext_sheet (decode i)).
have mass0 j : (0 <= (mass j)%:E)%E.
  have local := sheet_integrals j.
  have [I positive] := @nonnegative_measurable_function_integral R X (sheet j) (measures j) f local.1
    (@real_total_nonnegative_almost R X (sheet j) (measures j) tilt tilt0).
  by rewrite (measure_integral_unique I local) in positive.
have sum_W : is_measure_integral W f (nonnegative_sum setT (fun j => (mass j)%:E)).
  have eq_sum : nonnegative_sum setT (fun i : nat => ((1:R)%:E*(mass (decode i))%:E)%E)=
      nonnegative_sum setT (fun j => (mass j)%:E).
    rewrite -(reindex _ mass0).
    by apply: nonnegative_sum_ext=> i _; rewrite mul1e.
  rewrite eq_sum in ext_W.
  by apply: (measure_integral_graph_equivalent _ ext_W)=> x z; rewrite real_total_integrand_graph.
have measurable_levels mu a : is_measure_integral mu f a -> forall t, measure_measurable mu [set x | t < tilt x].
  move=> integral t.
  have preopen : open [set z : extended_real_line R | (t%:E < z)%E] by exact: order_strict_upper_ray_open.
  have measured := measurable_function_open_preimage integral.1 preopen.
  have equal : [set x | t < tilt x] = partial_function_preimage f [set z : extended_real_line R | (t%:E < z)%E].
    apply/seteqP; split=> x.
    - move=> hx; exists (tilt x)%:E; split; first by rewrite real_total_integrand_graph.
      by change (is_true (t%:E < (tilt x)%:E)%E); rewrite lte_fin.
    move=> [a' [value larger]].
    have same := (real_total_integrand_graph tilt x a').1 value.
    by change (is_true (t%:E < a')%E) in larger; move: larger; rewrite -same lte_fin.
  by rewrite equal.
have count_W := finite_measurable_set_countably_measurable (measure_measurable_whole measure_W)
  (le_lt_trans (dominated setT) finite_V).
have count_V := finite_measurable_set_countably_measurable (measure_measurable_whole measure_V) finite_V.
have comparison := @mk2_9_4_integral_comparison_from_superlevels R X X W V tilt tilt _ _ measure_W measure_V
  count_W count_V tilt0 tilt0 (measurable_levels _ _ sum_W) (measurable_levels _ _ int_V) sum_W int_V
  (fun z _ => dominated _).
have coef0 : (0:R) <= 2 * m%:R := mulr_ge0 (ler0n R 2) (ler0n R m).
have ordered : (total <= (2 * m%:R*v)%:E)%E.
  have scaled : ((2 * m%:R)%:E*nonnegative_sum setT (fun j => (mass j)%:E) <= (2 * m%:R*v)%:E)%E.
    rewrite (@EFinM R (2 * m%:R) v).
    apply: lee_wpmul2l; first by rewrite lee_fin.
    exact comparison.
  apply: le_trans _ scaled.
  rewrite -(@nonnegative_sum_scale R J setT (fun j => (mass j)%:E) (2 * m%:R) coef0 (fun j _ => mass0 j)).
  apply: nonnegative_sum_mono=> j _.
  by rewrite -EFinM lee_fin; exact: (andP (bounds j)).2.
have total0 : (0 <= total)%E := nonnegative_sum_nonnegative _ _.
have finite : total \is a fin_num by rewrite (ge0_fin_numE total0); exact: le_lt_trans ordered (ltry _).
exists (fine total); split; first exact: fine_ge0 total0.
split; first by rewrite fineK.
by move: ordered; rewrite -(fineK finite) lee_fin.
Qed.

End DecaySheetEnergySeries.
