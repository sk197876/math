(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    On a selected inner tube the two height bounds and the two small
    mass bounds give pointwise vanishing on the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealPower MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureSupportUP MeasureSupport
  MeasureIntegralUP MeasureNonnegativeZero SummableRealFunctionUP
  RealTotalCharacteristicBounds PartialFunctionUP.
From Federer Require Import MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral.
From OpenAI2026aer Require Import HeightConcentration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedHeight.
Variables (R : realType) (X : topologicalType).
Local Notation pow := (@real_power R).
Local Notation integral mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Local Notation cut D := (measure_restrict mu D).

(** Source for [aer_zero_height_on_support]: blueprint in:finish.
    The set of positive heights in the open part of the tube is open.
    A null set with this property misses the support. *)
Lemma aer_zero_height_on_support (D : set X) (z : X -> R) (p : R) :
  (forall x, 0 <= z x) -> open [set x | D x /\ 0 < z x] ->
  integral (cut D) (fun x => pow (z x) p) 0%R ->
  forall x, measure_support mu x -> D x -> z x = 0.
Proof.
move=> positive opened zero.
have m := measure_restrict_is_measure is_mu D.
have nonnegative := @real_total_nonnegative_almost R X (cut D) m
  (fun x => pow (z x) p) (fun x => real_power_nonnegative _ _).
have almost := nonnegative_integral_zero_almost_equal m zero nonnegative.
have null : mu [set x | D x /\ 0 < z x] = 0%E.
  rewrite /measure_almost_equal /measure_almost_everywhere /measure_restrict in almost.
  apply: (measure_null_subset is_mu _ almost)=> x [Dx zx]; split=> //.
  move=> [a [/real_total_integrand_graph eq_zero vanishes]].
  have a0 : (0 : \bar R)%E = a by exact: vanishes.
  have high := real_power_strictly_positive p zx.
  by move: high; rewrite (EFin_inj (etrans eq_zero (esym a0))) ltxx.
move=> x sx Dx; case: (eqVneq (z x) 0)=> // nonzero.
have zx : 0 < z x by rewrite lt_neqAle eq_sym nonzero positive.
exfalso; exact: ((measure_support_neighborhood_law
  (measure_support_specification mu) x).1 sx _ opened (conj Dx zx) null).
Qed.

(** Source for [aer_selected_height_vanishes]: blueprint in:finish,
    eq:in:heightlower, eq:in:highermoment and eq:in:influencemass.
    The exponent p is the higher exponent p_* of the blueprint.
    Within the tube D the height can be nonzero only over the region
    of influence. Its inverse image is I. *)
Theorem aer_selected_height_vanishes (p c C : R) (Q : nat) :
  2 < p -> 0 < c -> 0 < C ->
  exists e : R, 0 < e /\
    forall (D I : set X) (z : X -> R) (H v A B : R) (base error : \bar R),
      (forall x, 0 <= z x) -> open [set x | D x /\ 0 < z x] ->
      (forall x, D x -> ~ I x -> z x = 0) ->
      0 <= H -> 0 < v ->
      integral (cut D) (fun x => z x ^+ 2) A ->
      integral (cut D) (fun x => pow (z x) p) B ->
      c * H * v <= A -> B <= C * pow H (p/2) * v ->
      (mu (D `&` I) <= (Q%:R : R)%:E * base + error)%E ->
      (base <= (e*v)%:E)%E -> (error <= (e*v)%:E)%E ->
      H = 0 /\ forall x, measure_support mu x -> D x -> z x = 0.
Proof.
move=> p2 c0 C0.
have [e [e0 large]] := @aer_minimum_influence R X p c C Q p2 c0 C0.
exists e; split=> // D I z H v A B base error positive opened off Hge v0
  square higher lower upper mass small_base small_error.
have m := measure_restrict_is_measure is_mu D.
have zero : H = 0.
  case: (eqVneq H 0)=> // ne.
  have H0 : 0 < H by rewrite lt_neqAle eq_sym ne.
  have outside x : ~ (I `|` ~` D) x -> z x = 0.
    move=> absent; apply: off.
    - by apply: contrapT=> out; apply: absent; right.
    by move=> ix; apply: absent; left.
  have measure_bound : (cut D (I `|` ~` D) <= (Q%:R : R)%:E * base + error)%E.
    apply: le_trans _ mass; apply: (@measure_mono R X mu is_mu).
    by move=> x [Dx [Ix|no]]; [split | case: (no Dx)].
  have fraction := large _ _ _ _ _ _ _ _ _ m positive outside H0 v0 square higher
    lower upper measure_bound.
  by case: fraction; rewrite ltNge ?small_base ?small_error.
split=> //; apply: (aer_zero_height_on_support positive opened (p:=p)).
have Bge : 0 <= B.
  have he := measure_lower_integral_unique (measure_lower_integral_specification _ _) higher.2.2.
  rewrite -lee_fin -he; apply: (measure_lower_integral_nonnegative m).
  exact: (@real_total_nonnegative_almost R X (cut D) m
    (fun x => pow (z x) p) (fun x => real_power_nonnegative _ _)).
have p0 : 0 < p/2 by lra.
rewrite zero real_power_zero_base ?gt_eqF // mulr0 mul0r in upper.
have B0 : B = 0 by apply/eqP; rewrite eq_le Bge upper.
by rewrite B0 in higher.
Qed.
End SelectedHeight.
