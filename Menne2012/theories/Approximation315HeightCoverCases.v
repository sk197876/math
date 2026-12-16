(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    Split the balanced balls at the level 18 L t, where L is the
    available transverse bound. Retaining L in this split and in
    observation (i) allows the defect constant to depend only on
    n after the initial permitted reduction of L. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal lra.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureRestriction MeasureRestrictionSupport.
From Menne2012 Require Import Approximation315HeightDistribution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCoverCases.
Variables (R : realType) (X Y I0 : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Variables (I : set I0) (E : I0 -> set X) (B : I0 -> set Y) (F : set Y).
Variables (t h : I0 -> R) (d : X -> R) (g u : Y -> R) (C L : R).
Local Notation J := [set i | I i /\ (18*L*t i <= h i)%R].
Local Notation K := (I `\` J).
Hypotheses (count_I : countable I) (C0 : 0 <= C) (L0 : 0 <= L)
  (radius0 : forall i, I i -> 0 <= t i)
  (meas_B : forall i, I i -> measure_measurable nu (B i))
  (meas_F : measure_measurable nu F)
  (disjoint : forall i j, I i -> I j -> i != j -> forall y, B i y -> B j y -> False)
  (mass : forall i, I i -> (mu (E i) <= C%:E * nu (B i))%E)
  (balance : forall i, I i -> nu (B i `&` F) = nu (B i `\` F))
  (height : forall i x, I i -> E i x -> d x <= 6*L*t i+h i)
  (lip : forall i y, I i -> B i y -> F y -> h i - 2*L*t i <= g y)
  (step : forall i y, I i -> B i y -> u y = 2*t i).

Theorem menne_3_15_height_high_superlevel s :
  (mu ((\bigcup_(i in J) E i) `&` [set x | (s < d x)%R]) <=
    ((2*C)%:E) * nu (F `&` [set y | (s < 2*g y)%R]))%E.
Proof.
have sub_J : J `<=` I by move=> i [].
have count_J := sub_countable (subset_card_le sub_J) count_I.
have balanced_mass i (hi : J i) : (mu (E i) <= (2*C)%:E * nu (B i `&` F))%E.
  have hmass := meas_F (B i).
  have twice : nu (B i) = ((2:R)%:E * nu (B i `&` F))%E.
    rewrite muleC mule_natr mule2n.
    by move: hmass; rewrite -(@balance i hi.1).
  by move: (@mass i hi.1); rewrite twice muleA (muleC C%:E (2:R)%:E) -EFinM.
have meas_part i (hi : J i) := measure_measurable_intersection measure_nu (@meas_B i hi.1) meas_F.
have disjoint_part i j (hi : J i) (hj : J j) neq y (yi : (B i `&` F) y) (yj : (B j `&` F) y) :=
  @disjoint i j hi.1 hj.1 neq y yi.1 yj.1.
have upper i x (hi : J i) (hx : E i x) : d x <= (4/3)*h i.
  have h1 := @height i x hi.1 hx.
  have h2 : 18*L*t i <= h i := hi.2.
  lra.
have lower i y (hi : J i) (hy : (B i `&` F) y) : (4/3)*h i <= 2*g y.
  have h1 := @lip i y hi.1 hy.1 hy.2.
  have h2 : 18*L*t i <= h i := hi.2.
  have h3 := mulr_ge0 L0 (@radius0 i hi.1).
  lra.
have nu_F := measure_restrict_is_measure measure_nu F.
have mass_compare i (hi : J i) : (mu (E i) <= (2*C)%:E * measure_restrict nu F (B i `&` F))%E.
  rewrite measure_restrict_subset_value; [exact: balanced_mass hi | exact: subIsetr].
have meas_part_F i (hi : J i) : measure_measurable (measure_restrict nu F) (B i `&` F).
  exact: (@measure_restrict_measurable R Y nu F (B i `&` F) (meas_part i hi)).
exact: (@menne_3_15_height_distribution R X Y I0 mu (measure_restrict nu F)
  measure_mu nu_F J E (fun i => B i `&` F) d g (fun i => (4/3)*h i) (2*C) 2
  count_J (mulr_ge0 (ler0n R 2) C0) meas_part_F disjoint_part mass_compare upper lower s).
Qed.

Theorem menne_3_15_height_low_superlevel s :
  (mu ((\bigcup_(i in K) E i) `&` [set x | (s < d x)%R]) <=
    C%:E * nu [set y | (s < 12*L*u y)%R])%E.
Proof.
have sub_K : K `<=` I by move=> i [].
have count_K := sub_countable (subset_card_le sub_K) count_I.
have upper i x (hi : K i) (hx : E i x) : d x <= 24*L*t i.
  have h1 := @height i x hi.1 hx.
  have h2 : h i < 18*L*t i.
    rewrite ltNge; apply/negP=> order; apply: hi.2.
    exact: (conj hi.1 order).
  lra.
have lower i y (hi : K i) (hy : B i y) : 24*L*t i <= 12*L*u y.
  rewrite (@step i y hi.1 hy); lra.
exact: (@menne_3_15_height_distribution R X Y I0 mu nu measure_mu measure_nu K E B d u
  (fun i => 24*L*t i) C (12*L) count_K C0
  (fun i hi => @meas_B i hi.1) (fun i j hi hj => @disjoint i j hi.1 hj.1)
  (fun i hi => @mass i hi.1) upper lower s).
Qed.

End HeightCoverCases.
