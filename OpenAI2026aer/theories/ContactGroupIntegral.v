(** OpenAI (2026), proof of Proposition 4.3.
    Integrals on the two open parts of a bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra normedtype.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral RestrictedIntegralIdentity BorelRegularMeasureUP
  BorelFiniteRealProduct CharacteristicFunctionUP CharacteristicFunctionSealed
  CharacteristicBorel PushforwardMeasurableSets MeasureSupport
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionPreimages PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic MeasureDensity MeasureIntegralUniqueness RadonBorelRegularity
  RealTotalCharacteristicBounds StieltjesDaniellIntegral MeasureIntegralAlmostEquality
  RadonSupport PushforwardIntegral RadonWeightedPushforwardIntegral.
From OpenAI2026aer Require Import RealIntegrals WeightedImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupIntegral.
Variables (R : realType) (X Y Z : topologicalType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu)
  (mn : is_measure nu) (rn : is_radon_measure nu).
Variables (p : X -> Z) (q : Y -> Z).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (w : X -> line) (v : Y -> line) (K : set X).
Hypotheses (cp : continuous p) (cq : continuous q)
  (wn : forall x, 0 <= w x) (cw : continuous w)
  (cv : continuous v) (ck : compact K).
Variables (f : Z -> line) (C : R).
Hypotheses (bf : is_borel_function f) (cn : 0 <= C)
  (bound : forall z, `|f z| <= C)
  (inside : forall x, measure_support mu x -> f (p x) != 0 -> K x).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation law := (@CharacteristicFunction.laws R X).
Local Notation cut G := (fun x => f (p x) * chi G x * w x).

(** Source for [aer_contact_group_cut_integral]: blueprint
    eq:ct:group-budget-sum. Integrate first on the original
    bundle. Only its support over the compact patch matters. *)
Lemma aer_contact_group_cut_integral (G : set X) :
    borel_set G -> exists a : R, int mu (cut G) a.
Proof.
move=> bg.
pose h x := f (p x)*chi G x.
have hb := borel_finite_real_product
  (borel_function_composition (continuous_borel_function cp) bf)
  ((@borel_iff_characteristic_borel R X G).1 bg).
have high x : `|h x| <= C.
  rewrite /h; case: (pselect (G x))=> gx.
  - by rewrite (characteristic_on_set (law _) gx) mulr1; exact (bound _).
  by rewrite (characteristic_off_set (law _) gx) mulr0 normr0.
have keep x (sx : measure_support mu x) (nz : h x != 0) : K x.
  apply: (@inside x sx); case: (eqVneq (f (p x)) 0)=> // zero.
  by rewrite /h zero mul0r eqxx in nz.
have cid : continuous (@id X) := fun x => @cvg_id X (nbhs x).
have [a [val _]] := @aer_weighted_test R X X mu mm rm id cid w wn cw K ck
  h C hb cn high keep.
by exists a.
Qed.

(** Source for [aer_contact_group_cut_transfer]: blueprint
    eq:ct:group-budget-sum. The inclusion of the smaller bundle
    has image measure equal to the restriction. *)
Lemma aer_contact_group_cut_transfer (G : set X) (i : Y -> X) (a : R) :
    open G -> measure_pushforward i nu = measure_restrict mu G ->
    (forall y, q y = p (i y)) -> (forall y, v y = w (i y)) ->
    int mu (cut G) a -> int nu (fun y => f (q y)*v y) a.
Proof.
move=> bg same point weight src.
pose h x := f (p x)*w x.
have eqn : (fun y => f (q y)*v y) = (fun y => h (i y)).
  by apply: funext=> y; rewrite point weight.
have meas : is_measure_measurable_function nu (real_total_integrand (fun y => h (i y))).
  rewrite -eqn; exact (aer_borel_real_integrand mn rn (borel_finite_real_product
    (borel_function_composition (continuous_borel_function cq) bf)
    (continuous_borel_function cv))).
rewrite eqn; apply: (@real_total_pushforward_integral_iff R Y X nu mn i h meas _).2.
have mg := radon_open_measurable rm bg.
rewrite same; apply: (@restricted_integral_zero_extension_iff R X mu mm G _ _ mg).2.
have on x (gx : G x) : cut G x = h x.
  by rewrite (characteristic_on_set (law _) gx) mulr1.
have off x (gx : ~ G x) : cut G x = 0.
  by rewrite (characteristic_off_set (law _) gx) mulr0 mul0r.
exact ((@real_subset_integral_total R X mu G h (cut G) _ on off).2 src).
Qed.

(** Source for [aer_contact_group_cut_split]: blueprint
    eq:ct:group-budget-sum. The two open parts cover the
    support wherever the test is nonzero. No exceptional fibre
    enters the identity. *)
Theorem aer_contact_group_cut_split (G : bool -> set X) :
    (forall b, borel_set (G b)) ->
    (forall x, measure_support mu x -> f (p x) != 0 -> (G true x <-> ~ G false x)) ->
    exists a : bool -> R, (forall b, int mu (cut (G b)) (a b)) /\
      int mu (fun x => f (p x)*w x) (a true+a false).
Proof.
move=> bg both.
have [a ia] := choice (fun b => aer_contact_group_cut_integral (bg b)).
exists a; split=> //.
apply: (measure_integral_almost_equal mm (real_total_integral_add mm (ia true) (ia false))).
apply: (@measure_almost_everywhere_mono R X mu mm (measure_support mu) _ _
  (radon_support_complement_null mm rm))=> x sx.
exists (f (p x)*w x)%:E; split; apply/real_total_integrand_graph=> //.
case: (eqVneq (f (p x)) 0)=> [eq|nz]; first by rewrite eq !mul0r addr0.
case: (pselect (G false x))=> fx.
- have tx : ~ G true x by move=> hit; exact (((both x sx nz).1 hit) fx).
  by rewrite (characteristic_on_set (law _) fx) (characteristic_off_set (law _) tx)
    mulr0 mul0r add0r mulr1.
by rewrite (characteristic_off_set (law _) fx)
  (characteristic_on_set (law _) ((both x sx nz).2 fx)) mulr0 mul0r addr0 mulr1.
Qed.
End GroupIntegral.
