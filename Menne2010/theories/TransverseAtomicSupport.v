(** Menne (2010), 3.1, p. 379.
    The transverse measure has locally finite support
    wherever it is concentrated on atoms of mass at
    least one. Each compact set contains only finitely
    many such atoms by finite additivity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality finmap reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanClosedBallCompact MetricClosedBalls MeasureUP MeasureBasic MeasureFiniteAdditivity
  MeasureAlmostBasic MeasureSupportUP MeasureSupport RadonMeasureUP RadonBorelRegularity
  NonnegativeSum NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TransverseAtomicSupport.
Variables (R : realType) (l : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R l)).
Variable nu : set Y -> \bar R.
Hypotheses (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation atoms := [set y : Y | (1 <= nu [set y])%E].

Lemma menne_transverse_atoms_locally_finite (K : set Y) :
  compact K -> finite_set (K `&` atoms).
Proof.
move=> compact_K.
have h : (nonnegative_sum K (fun y => nu [set y]) <= nu K)%E.
  apply: nonnegative_sum_least=> B inside_B.
  have masses := @measure_finite_disjoint_additivity R Y Y nu measure_nu (fun y : Y => [set y]) B.
  have same_union : (\bigcup_(j in [set` B]) [set j]) = [set` B].
    apply/seteqP; split=> x.
    - by move=> [j hj ->].
    - by move=> hx; exists x.
  have same_sum : nu [set` B] = \sum_(j <- B) nu [set j].
    rewrite -same_union; apply: masses.
    - move=> y _; exact: (@radon_compact_measurable R Y nu measure_nu radon_nu _ (@compact_set1 Y y)).
    - move=> j k _ _ neq z hzj hzk.
      by have e : j = k := eq_trans (esym hzj) hzk; move: neq; rewrite e eqxx.
  rewrite -same_sum.
  exact: (@measure_mono R Y nu measure_nu [set` B] K (fun y hy => inside_B y hy)).
apply: (@nonnegative_sum_threshold_finite R Y K (fun y => nu [set y]) 1 ltr01).
exact: (le_lt_trans h (@radon_compact_finite R Y nu radon_nu K compact_K)).
Qed.

Theorem menne_transverse_atomic_support (U : set Y) :
  open U -> nu (U `\` atoms) = 0%E ->
  U `&` measure_support nu = U `&` atoms /\
  forall y, U y -> measure_support nu y ->
    exists W : set Y, [ /\ open W, W y, W `<=` U & W `&` measure_support nu = [set y] ].
Proof.
move=> open_U concentration.
have local_cover y : U y -> exists W F : set Y,
    [ /\ open W, W y, W `<=` U, finite_set F & W `&` atoms `<=` F ].
  move=> hy; exists (U `&` [set z : Y | mdist y z < 1]), ((@metric_closed_ball R Y y 1) `&` atoms).
  split.
  - exact: openI open_U (@metric_open_ball_open R Y y 1).
  - split; first exact: hy.
    by rewrite /= mdistxx ltr01.
  - by move=> z [hz _].
  - exact: menne_transverse_atoms_locally_finite (@euclidean_closed_metric_ball_compact R l y 1).
  - by move=> z [[_ hb] atom_z]; split; first exact: ltW hb.
have closed_finite (F : set Y) : finite_set F -> closed F.
  have accessible_Y : @accessible_space Y := @hausdorff_accessible Y (@metric_hausdorff R Y).
  exact: ((proj1 (@accessible_finite_set_closed Y)) accessible_Y F).
have atom_support : atoms `<=` measure_support nu.
  move=> y hy; apply: (proj2 (measure_support_neighborhood_law (measure_support_specification nu) y)).
  move=> W _ hyW zero.
  have h := @measure_mono R Y nu measure_nu [set y] W (fun z hz => eq_ind_r W hyW hz).
  by have := le_trans hy h; rewrite zero lee_fin ler10.
have support_atoms : U `&` measure_support nu `<=` atoms.
  move=> y [hyU hy_support]; case: (pselect (atoms y))=> // hy_not_atom.
  have [W [F [open_W hyW W_U finite_F covers]]] := local_cover y hyU.
  have covers' : W `&` atoms `<=` F `&` atoms by move=> z hz; split; [exact: covers z hz | exact: hz.2].
  pose B := W `\` (F `&` atoms).
  have open_B : open B := openI open_W (closed_openC (closed_finite _ (finite_setIl _ finite_F))).
  have hyB : B y by split; first exact: hyW; move=> [_ h]; exact: hy_not_atom h.
  have B_null : nu B = 0%E.
    apply: (@measure_null_subset R Y nu measure_nu B (U `\` atoms) _ concentration).
    by move=> z [hz outside]; split; first exact: W_U z hz; move=> inside; apply: outside; exact: covers' z (conj hz inside).
  exfalso; exact: (proj1 (measure_support_neighborhood_law (measure_support_specification nu) y)
    hy_support B open_B hyB B_null).
split.
- apply/seteqP; split=> z [hzU h].
  + split; first exact: hzU.
    exact: support_atoms z (conj hzU h).
  + split; first exact: hzU.
    exact: atom_support z h.
- move=> y hyU hy_support.
  have [W [F [open_W hyW W_U finite_F covers]]] := local_cover y hyU.
  pose B := W `\` (F `\` [set y]).
  have open_B : open B := openI open_W (closed_openC (closed_finite _ (finite_setIl _ finite_F))).
  have hyB : B y by split; first exact: hyW; move=> [_ h]; exact: h erefl.
  exists B; split; [exact open_B | exact hyB | by move=> z [hz _]; exact: W_U z hz |].
  apply/seteqP; split=> z.
  + move=> [[hzW outside] hz_support]; case: (pselect (z = y))=> // different.
    exfalso; apply: outside; split; last exact: different.
    exact: covers z (conj hzW (support_atoms z (conj (W_U z hzW) hz_support))).
  + by move=> ->; split.
Qed.

End TransverseAtomicSupport.
