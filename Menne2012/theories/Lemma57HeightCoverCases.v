(** Menne (2012), proof of Lemma 5.7(8), pp. 34–35.
    Split the disjoint balanced balls at height 24 times the
    radius. The high class compares with three times the
    comparison height, and the low class with 48 times the
    step function of the selected radii. *)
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

Section ComparisonBallCases.
Variables (R : realType) (X Y I0 : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Variables (I : set I0) (E : I0 -> set X) (B : I0 -> set Y) (F : set Y).
Variables (t h : I0 -> R) (d : X -> R) (g u : Y -> R) (C : R).
Local Notation J := [set i | I i /\ (24*t i <= h i)%R].
Local Notation K := (I `\` J).
Hypotheses (count_I : countable I) (C0 : 0 <= C)
  (meas_B : forall i, I i -> measure_measurable nu (B i))
  (meas_F : measure_measurable nu F)
  (disjoint : forall i j, I i -> I j -> i != j -> forall y, B i y -> B j y -> False)
  (mass : forall i, I i -> (mu (E i) <= C%:E * nu (B i))%E)
  (balance : forall i, I i -> nu (B i `&` F) = nu (B i `\` F))
  (height : forall i x, I i -> E i x -> d x <= 24*t i+h i)
  (lip : forall i y, I i -> B i y -> F y -> h i-8*t i <= g y)
  (step : forall i y, I i -> B i y -> u y = t i).

Theorem menne2012_5_7_8_high_superlevel s :
  (mu ((\bigcup_(i in J) E i) `&` [set x | (s < d x)%R]) <=
    (2*C)%:E * nu (F `&` [set y | (s < 3*g y)%R]))%E.
Proof.
have sub_J : J `<=` I by move=> i [].
have count_J := sub_countable (subset_card_le sub_J) count_I.
pose nu_F := measure_restrict nu F.
have measure_F := measure_restrict_is_measure measure_nu F.
pose part i := B i `&` F.
have meas_part i (hi : J i) : measure_measurable nu_F (part i).
  exact: (measure_restrict_measurable F (measure_measurable_intersection measure_nu (@meas_B i hi.1) meas_F)).
have disjoint_part i j (hi : J i) (hj : J j) neq y (yi : part i y) (yj : part j y) :=
  @disjoint i j hi.1 hj.1 neq y yi.1 yj.1.
have scaled_mass i (hi : J i) : (mu (E i) <= (2*C)%:E * nu_F (part i))%E.
  rewrite /nu_F measure_restrict_subset_value; last exact: subIsetr.
  have twice : nu (B i) = ((2:R)%:E * nu (part i))%E.
    rewrite muleC mule_natr mule2n /part.
    by move: (meas_F (B i)); rewrite -(@balance i hi.1).
  by move: (@mass i hi.1); rewrite twice muleA (muleC C%:E (2:R)%:E) -EFinM.
have upper i x (hi : J i) (hx : E i x) : d x <= 2*h i.
  have h1 := @height i x hi.1 hx.
  have h2 : 24*t i <= h i := hi.2.
  lra.
have lower i y (hi : J i) (hy : part i y) : 2*h i <= 3*g y.
  have h1 := @lip i y hi.1 hy.1 hy.2.
  have h2 : 24*t i <= h i := hi.2.
  lra.
exact: (@menne_3_15_height_distribution R X Y I0 mu nu_F measure_mu measure_F J E part d g
  (fun i => 2*h i) (2*C) 3 count_J (mulr_ge0 (ler0n R 2) C0)
  meas_part disjoint_part scaled_mass upper lower s).
Qed.

Theorem menne2012_5_7_8_low_superlevel s :
  (mu ((\bigcup_(i in K) E i) `&` [set x | (s < d x)%R]) <=
    C%:E * nu [set y | (s < 48*u y)%R])%E.
Proof.
have sub_K : K `<=` I by move=> i [].
have count_K := sub_countable (subset_card_le sub_K) count_I.
have upper i x (hi : K i) (hx : E i x) : d x <= 48*t i.
  have h1 := @height i x hi.1 hx.
  have h2 : h i < 24*t i by rewrite ltNge; apply/negP=> order; exact: (hi.2 (conj hi.1 order)).
  lra.
have lower i y (hi : K i) (hy : B i y) : 48*t i <= 48*u y.
  by rewrite (@step i y hi.1 hy).
exact: (@menne_3_15_height_distribution R X Y I0 mu nu measure_mu measure_nu K E B d u
  (fun i => 48*t i) C 48 count_K C0
  (fun i hi => @meas_B i hi.1) (fun i j hi hj => @disjoint i j hi.1 hj.1)
  (fun i hi => @mass i hi.1) upper lower s).
Qed.

End ComparisonBallCases.
