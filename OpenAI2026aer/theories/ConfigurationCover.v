(** OpenAI (2026), Lemma 2.7 and Proposition 8.4.
    The higher moment in physical coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground HausdorffMeasure PositiveMetricDensityCarrier
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureSupport
  MetricDensities PartialFunctionUP Hom InnerNorm NormDifferentialUP NormClassOneUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From OpenAI2026aer Require Import ProjectionMass DensityCount MatchedEntry
  NormalList ConfigurationMoment.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity MeasureIntegralUP SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationCover.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Variables (p : X -> X) (F : E -> Hom E E) (S K : set X).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (dp : is_norm_class_one_field N N U p F)
  (proper : @aer_proper_on_support R n m U V p S)
  (ck : compact K) (ks : K `<=` S).
Local Notation L := (@metric_subset R G (pi @^-1` U)).
Local Notation pos := (fun z : L => pi (set_val z)).
Local Notation counted := (@aer_counted_points R n m U V F).
Local Notation length := (fun x : X => N (x-p x)).
Variables (b Q : nat) (qp : (0 < Q)%N).
Local Notation E0 := (R_n R (n-m)).
Local Notation h0 := (@euclidean_inner_productP R (n-m)).
Local Notation N0 := (inner_norm h0).
Local Notation len := (fun z : L => length (pos z)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation disk Y := (base @^-1` Y).
Local Notation pow := (@real_power R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation on_disk Y f a := (int (measure_restrict V (disk Y)) f a).

(** Source for [aer_distance_on_ball]: blueprint lt:config,
    eq:lt:config-moment. Measure the distances in physical units and
    extend them by zero off the ball. *)
Definition aer_distance_on_ball (Y : set X) (h : X -> E0) (a : 'I_Q -> E0)
    (z : L) :=
  if asbool (Y (base z)) then aer_list_distance qp a (h (pos z)) else 0.

(** Source for [aer_configuration_cover]: blueprint in:finish,
    from eq:in:heightlower to eq:in:highermoment. Y is the cover and
    A gives the sets of matched fibres. The normal coordinates h may
    depend on the ball. Only one direction of the matching is used. *)
Definition aer_configuration_cover (I O : set X) (d M beta H0 r : R) :=
  exists (Y A : 'I_b -> set X) (h : 'I_b -> X -> E0) (a : 'I_b -> 'I_Q -> E0),
    (forall y, I y -> exists i, Y i y) /\
    forall i, [ /\ A i `<=` K `&` O `&` Y i,
      ((d*r^+m)%:E <= H (A i))%E,
      (forall x, U x -> Y i (p x) -> N0 (h i x) = length x),
      (forall y, A i y -> forall j, exists x,
        [/\ counted x, p x = y & N0 (a i j-h i x) <= M*Num.sqrt H0]) &
      exists B, int V (fun z => pow (aer_distance_on_ball (Y i) (h i) (a i) z) beta) B /\
        B <= M*pow H0 (beta/2)*r^+m ].

(** Source for [aer_configuration_higher_moment]: blueprint in:finish,
    eq:in:highermoment. The constant is uniform in the radius, height
    and cover, once the number of balls has been fixed. *)
Theorem aer_configuration_higher_moment (d M beta L0 : R) :
  0 < d -> 0 <= M -> 2 < beta -> 0 <= L0 ->
  exists C : R, 0 < C /\
    forall (I O : set X) (H0 r B G0 : R), I `<=` O ->
      measure_measurable V (disk I) -> measure_measurable V (disk O) ->
      0 < H0 -> 0 < r -> aer_configuration_cover I O d M beta H0 r ->
      on_disk O (fun z => (len z)^+2) B -> B <= L0*H0*r^+m ->
      on_disk I (fun z => pow (len z) beta) G0 ->
      G0 <= C*pow H0 (beta/2)*r^+m.
Proof.
move=> dp0 m0 bp l0.
have [v [vp lower]] := aer_matched_entry ou integral stationary dp proper ck ks dp0.
pose entry := Num.sqrt ((1+L0)/v)+M.
pose cost := pow (2*entry) (beta-2)*L0+pow 2 beta*(b%:R*M).
have cp : 0 <= cost.
  by rewrite /cost addr_ge0 ?mulr_ge0 ?real_power_nonnegative ?ler0n.
exists (1+cost); split; first by rewrite ltr_wpDr.
move=> I O H0 r B G0 io mi mo hp rp cover ib budget ig.
destruct cover as [Y [A [h [a [covers local]]]]].
pose D := fun i => aer_distance_on_ball (Y i) (h i) (a i).
have moments i : exists t, int V (fun z => pow (D i z) beta) t /\
    t <= M*pow H0 (beta/2)*r^+m.
  by have [_ _ _ _ it] := local i.
have d0 i z : 0 <= D i z.
  by rewrite /D /aer_distance_on_ball; case: asboolP=> _ //;
     rewrite /aer_list_distance inner_norm_nonnegative.
have near z : (disk I) z -> exists (i : 'I_b) t, len z <= t+D i z /\
    ((v*r^+m)%:E <= measure_restrict V (disk O)
      [set w | (t <= len w+M*Num.sqrt H0)%R])%E.
  move=> iz; have [i yi] := covers _ iz.
  have [sub big eqn matches _] := local i.
  have [j bound] := aer_list_height qp (a i) (h i (pos z)).
  exists i, (N0 (a i j)); split.
  - rewrite /D /aer_distance_on_ball (asboolT yi).
    by rewrite (eqn _ (set_valP z) yi) in bound.
  apply: (@lower O (A i) r (N0 (a i j)) (M*Num.sqrt H0) _ _ big).
  - by move=> y ay; have [[ky _] _] := sub y ay.
  - by move=> y ay; have [[_ oy] _] := sub y ay.
  move=> y ay; have [x [cx xy boundx]] := matches y ay j.
  exists x; split=> //.
  have hx := aer_list_matched boundx.
  have yx : Y i (p x) by rewrite xy; exact (sub y ay).2.
  by rewrite (eqn x cx.1 yx) in hx.
have sub : disk I `<=` disk O by move=> z iz; exact: io _ iz.
have hi := @aer_configuration_moment R L V integral.1.1 b beta L0 M v H0 (r^+m)
  (disk O) (disk I) len D B G0 bp l0 m0 vp hp (exprn_gt0 m rp) mo mi sub
  (fun z => inner_norm_nonnegative hB _) d0 ib budget ig moments near.
exact (le_trans hi (ler_wpM2r (ltW (exprn_gt0 m rp))
  (ler_wpM2r (real_power_nonnegative _ _) (ler_wpDl ler01 (lexx cost))))).
Qed.

End ConfigurationCover.
