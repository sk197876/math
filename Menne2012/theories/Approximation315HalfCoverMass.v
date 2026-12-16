(** Menne (2010), proof of Lemma 3.15(6), p. 398, and
    Menne (2012), proof of Lemma 5.7(8), p. 35. The disjoint
    balanced balls have at most twice the total missing base mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableAdditivity
  NonnegativeSum NonnegativeSumSupport NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfCoverMass.
Variables (R : realType) (X J : choiceType).
Variable mu : set X -> \bar R.
Hypothesis measure_mu : is_measure mu.
Variables (base Y : set X) (I : set J) (B : J -> set X).

Theorem menne_3_15_half_cover_mass :
  countable I -> measure_measurable mu Y ->
  (forall i, I i -> measure_measurable mu (B i)) ->
  (forall i, I i -> B i `<=` base) ->
  (forall i j, I i -> I j -> i != j -> forall x, B i x -> B j x -> False) ->
  (forall i, I i -> mu (B i `&` Y) = mu (B i `\` Y)) ->
  (mu (\bigcup_(i in I) B i) <= ((2:R)%:E)*mu (base `\` Y))%E.
Proof.
move=> count_I meas_Y meas_B inside disjoint balance.
have h_mass := @measure_countable_disjoint_additivity R X J mu measure_mu I B
  count_I meas_B disjoint.
pose C i := B i `\` Y.
have meas_C i : I i -> measure_measurable mu (C i).
  move=> hi.
  exact: (measure_measurable_difference measure_mu (meas_B i hi) meas_Y).
have disjoint_C i j : I i -> I j -> i != j -> forall x, C i x -> C j x -> False.
  by move=> hi hj ij x [Bx _] [Bx' _]; exact: disjoint i j hi hj ij x Bx Bx'.
have h_missing := @measure_countable_disjoint_additivity R X J mu measure_mu I C
  count_I meas_C disjoint_C.
have twice i : I i -> mu (B i) = (((2:R)%:E) * mu (C i))%E.
  move=> hi.
  have h := meas_Y (B i).
  rewrite (balance i hi) in h.
  change (mu (B i) = ((2%:R : R)%:E * mu (C i))%E).
  by rewrite muleC mule_natr mule2n.
have h0 : (0 : R) <= 2 by rewrite ler0n.
have scale := @nonnegative_sum_scale R J I (fun i => mu (C i)) 2 h0
  (fun i _ => measure_nonnegative measure_mu _).
rewrite h_mass (nonnegative_sum_ext twice) scale -h_missing.
apply: lee_wpmul2l; first by rewrite lee_fin.
apply: (@measure_mono R X mu measure_mu)=> x [i hi [hx not_Y]].
by split=> //; exact: inside i hi x hx.
Qed.

End HalfCoverMass.
