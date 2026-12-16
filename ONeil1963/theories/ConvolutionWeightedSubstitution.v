(** O'Neil (1963), Lemma 1.5, equation (1.7), p. 133.
    The weighted subgraph of the clipped rearrangement
    gives the change from distribution to rearrangement
    variables by Tonelli, including level sets of positive mass. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality set_interval.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure
  MeasureCountableClosure MeasureDensityUP MeasureDensity MeasureChangeOfDensity PartialDensityProduct
  CountablyMeasurableUP CountablyMeasurableSubsets CountablyMeasurableProduct
  ProductMeasure ProductSections ProductRectangleMeasurability ProductSetFubini
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionBasic PartialExtendedOrderLoci MeasurableFunctionUP
  ExtendedRealBounds LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedDistribution RearrangedAverage
  RearrangedWeightedSuperlevels RearrangedPositiveDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionWeightedSubstitution.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (eta : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (u : R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Local Notation star_f := (@oneil_1_2_rearrangement R X mu f).
Local Notation star_g := (@oneil_1_2_rearrangement R Y eta g).
Local Notation density_value := (@oneil_1_5_positive_rearranged_density R Y eta g).
Local Notation density := (partial_function_total (fun t : R => (density_value t : extended_real_line R))).
Local Notation nu := (measure_with_density Leb density).
Local Notation cost v := (distribution v*oneil_1_2_rearranged_average eta g (fine (distribution v)))%E.
Local Notation layers := (fun v : R => (if 0 < v < u then cost v else 0%E : \bar R)).
Local Notation clip t := (if 0 < t then Order.min u%:E (star_f t) else 0%E).
Local Notation clips := (partial_function_total (fun t : R => (clip t : extended_real_line R))).
Local Notation weighted := (fun t : R => (clip t * star_g t)%E).

Theorem oneil_1_5_weighted_rearrangement_substitution (a : \bar R) :
  is_measure mu -> 0 <= u -> (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  (forall v, 0 < v -> (distribution v < +oo)%E) ->
  is_measure_measurable_function Leb density -> is_measure_measurable_function Leb clips ->
  measure_countably_measurable nu setT ->
  (is_measure_integral Leb (partial_function_total layers) a <->
   is_measure_integral Leb (partial_function_total weighted) a).
Proof.
move=> measure_mu u0 measurable_f finite measured_density measured_clips count_nu.
have density0 := @oneil_1_5_positive_rearranged_density_nonnegative R Y eta g.
have measure_nu := @measure_with_density_is_measure R R Leb measure_Leb density density0.
pose phi := product_measure measure_Leb measure_nu.
have measure_phi := product_measure_is_measure measure_Leb measure_nu.
pose S := [set p : R*R | (0 < p.1 < u) /\ 0 < p.2 /\ (p.1%:E < star_f p.2)%E].
pose H (v : R) := [set t : R | 0 < t /\ (v%:E < star_f t)%E].
pose I (v : R) := [set b : R | 0 < b < Num.min u v].
have rectangle : S = \bigcup_(q : rat) (I (ratr q) `*` H (ratr q)).
  apply/seteqP; split=> [[v t] [/andP[v0 vu] [t0 vstar]]|[v t] [q _ [/andP[v0 vq] [t0 qstar]]]].
  - have [q [vq qstar]] := @extended_rationals_order_dense R _ _ vstar.
    exists q=> //; split; last by split.
    by apply/andP; split=> //; rewrite lt_min vu; move: vq; rewrite lte_fin.
  have /andP[vu vq'] : (v < u) && (v < (ratr q : R)) by move: vq; rewrite lt_min.
  split; first by apply/andP; split.
  split=> //; apply: lt_trans _ qstar; by rewrite lte_fin.
have measured_S : measure_measurable phi S.
  rewrite rectangle; apply: (measure_measurable_countable_union measure_phi); first exact: countableP.
  move=> q _.
  have eqI : I (ratr q) = `]0,Num.min u (ratr q)[%classic.
    by rewrite set_itvoo.
  case: (leP 0 (ratr q : R))=> q0.
  - apply: (@product_measure_rectangle_measurable R R R Leb nu measure_Leb measure_nu).
    + rewrite eqI; exact: lebesgue_scalar_open_interval_measurable.
    apply: (@measure_with_density_measurable R R Leb measure_Leb density _ density0).
    exact: (@oneil_1_2_rearranged_superlevel_measurable R X mu f (ratr q) measure_mu measurable_f q0).
  have empty : I (ratr q) = (set0 : set R).
    apply/seteqP; split=> v // /andP[v0 vq].
    have w : v < (ratr q : R) by move: vq; rewrite lt_min=> /andP[].
    by move: (lt_trans (lt_trans v0 w) q0); rewrite ltxx.
  by rewrite empty set0X; exact: measure_measurable_empty measure_phi.
have count_S : measure_countably_measurable phi S.
  apply: (measurable_subset_countably_measurable measure_phi measured_S (subsetT S)).
  exact: (product_whole_countably_measurable measure_Leb measure_nu (lebesgue_scalar_countably_measurable R) count_nu).
have [_ [_ [horizontal vertical]]] := @product_set_fubini R R R Leb nu measure_Leb measure_nu S count_S.
have layer_value : is_measure_integral Leb (partial_function_total layers) (phi S).
  apply: (@measure_integral_almost_equal R R Leb measure_Leb _ _ _ horizontal).
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> v _; exists (nu (product_vertical_section S v)); split; first by [].
  change ((if 0 < v < u then cost v else 0%E) = nu (product_vertical_section S v)).
  case: ifP=> v_inside.
  - have v0 := (andP v_inside).1.
    have same : product_vertical_section S v = H v by apply/seteqP; split=> t; [by move=> []|move=> [t0 h]; split].
    by rewrite same (@oneil_1_5_rearranged_weighted_superlevel R X Y mu eta f g v
      measure_mu measurable_f measured_density (ltW v0) (finite v v0)).
  have empty : product_vertical_section S v = set0.
    by apply/seteqP; split=> t // [vin _]; move: v_inside; rewrite vin.
  by rewrite empty (measure_empty measure_nu).
have clip_value : is_measure_integral nu clips (phi S).
  apply: (@measure_integral_almost_equal R R nu measure_nu _ _ _ vertical).
  apply: (@measure_almost_everywhere_mono R R nu measure_nu _ _ _ (measure_almost_everywhere_true measure_nu)).
  move=> t _; exists (Leb (product_horizontal_section S t)); split; first by [].
  change ((if 0 < t then Order.min u%:E (star_f t) else 0%E) = Leb (product_horizontal_section S t)).
  case: ifP=> t0.
  - have nonnegative : (0 <= Order.min u%:E (star_f t))%E.
      by rewrite le_min lee_fin u0 oneil_1_2_rearrangement_nonnegative.
    rewrite -(@oneil_1_2_initial_interval R _ nonnegative).
    congr (Leb _); apply/seteqP; split=> v.
    + move=> [v0 vmin]; move: vmin; rewrite lt_min lte_fin=> /andP[vu vstar].
      by split; first by apply/andP.
    move=> [/andP[v0 vu] [_ vstar]]; split=> //.
    by rewrite lt_min lte_fin vu.
  have empty : product_horizontal_section S t = set0.
    by apply/seteqP; split=> v // [_ [contra _]]; move: t0; rewrite contra.
  by rewrite empty (measure_empty measure_Leb).
have via_density := (@measure_density_integral_iff R R Leb nu measure_Leb density clips
  (measure_with_density_laws Leb density) measured_density density0 measured_clips (phi S)).1 clip_value.
have weighted_value : is_measure_integral Leb (partial_function_total weighted) (phi S).
  apply: (measure_integral_graph_equivalent _ via_density)=> t z.
  rewrite partial_density_product_graph.
  change ((exists a b, clip t=a /\ density_value t=b /\ (a*b)%E=z) <-> weighted t=z).
  have same : (clip t*density_value t)%E=weighted t.
    by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; rewrite ?mul0e.
  rewrite -same; split; first by move=> [v [w [<- [<- h]]]].
  by move=> h; exists (clip t),(density_value t).
split; move=> integral.
- by rewrite (measure_integral_unique integral layer_value).
by rewrite (measure_integral_unique integral weighted_value).
Qed.

End ConvolutionWeightedSubstitution.
