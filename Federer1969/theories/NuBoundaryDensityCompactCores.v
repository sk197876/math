(** Federer (1969), 4.2.15, p. 412, lines 26--30. A finite
    Radon measure on a measurable set is carried by pairwise
    disjoint compact subsets of that set. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP
  RadonCompactApproximation TopologicalBorel BorelRegularMeasureUP
  RadonBorelRegularity ExtendedRealReciprocalBounds MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityCompactCores.
Variable R : realType.
Variable X : topologicalType.
Hypothesis hX : hausdorff_space X.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Hypothesis hr : is_radon_measure mu.
Hypothesis hFinite : (mu setT < +oo)%E.
Variable A : set X.
Hypothesis hA : measure_measurable mu A.

(** Source for [nu_boundary_density_compact_cores]: the disjoint compact
    carrier required in Federer 4.2.15, p. 412, by compact approximation
    of the Borel remainders, 2.2.3, p. 61. *)
Lemma nu_boundary_density_compact_cores :
  exists K : nat -> set X,
    (forall i, compact (K i) /\ K i `<=` A) /\
    (forall i j, i <> j -> K i `&` K j = set0) /\
    mu (A `\` \bigcup_i K i) = 0%E.
Proof.
have hBR := radon_borel_regular hm hr.
have hPick i B : exists E, compact E /\ E `<=` B /\
    (measure_measurable mu B -> (mu (B `\` E) < (i.+1%:R)^-1%:E)%E).
  case: (pselect (measure_measurable mu B))=> hB; last first.
    by exists set0; split; [exact: compact0|split].
  have hBf := le_lt_trans (measure_mono hm (subsetT B)) hFinite.
  have he : (0 : R) < (i.+1%:R)^-1 by rewrite invr_gt0 ltr0n.
  have [E [hE [hEB hB'E]]] := radon_compact_approximation hm hr hB hBf he.
  by exists E.
pose pick i B := projT1 (cid (hPick i B)).
have hP i B := projT2 (cid (hPick i B)).
pose next i B := B `\` pick i B.
pose rem := fix rem i := if i is j.+1 then next j (rem j) else A.
pose K i := pick i (rem i).
have eRem i : rem i.+1 = rem i `\` K i by [].
have hKc i : compact (K i) := (hP i (rem i)).1.
have hKrem i : K i `<=` rem i := (hP i (rem i)).2.1.
have hKm i : measure_measurable mu (K i) :=
  borel_regular_borel_measurable hm hBR
    (closed_borel_set (compact_closed hX (hKc i))).
have hRem i : measure_measurable mu (rem i).
  elim: i => // i ih; rewrite eRem.
  exact: measure_measurable_difference ih (hKm i).
have hIncl i j : (i <= j)%N -> rem j `<=` rem i.
  elim: j => [|j ih]; first by rewrite leqn0 => /eqP ->.
  case: (leqP i j)=> hij hle.
    by rewrite eRem=> x [hx _]; exact: ih hij x hx.
  have -> : i = j.+1 by apply/eqP; rewrite eqn_leq hle hij.
  exact: subset_refl.
have hDisj i j : (i < j)%N -> K i `&` K j = set0.
  move=> hij; apply/seteqP; split=> // x [hi hj].
  have hRj := hIncl i.+1 j hij x (hKrem j x hj).
  rewrite eRem in hRj.
  exact: hRj.2 hi.
exists K; split.
  move=> i; split; first exact: hKc.
  exact: subset_trans (hKrem i) (hIncl 0%N i (leq0n _)).
split.
  move=> i j hNe; case: (ltnP i j) => hij; first exact: hDisj.
  have hji : (j < i)%N.
    by rewrite ltn_neqAle hij andbT; apply/eqP=> eq; exact: hNe (esym eq).
  by rewrite setIC; exact: hDisj.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: (@extended_real_reciprocal_upper_bound R _ 0)=> i.
rewrite add0r; apply: le_trans _ (ltW ((hP i (rem i)).2.2 (hRem i))).
apply: (@measure_mono R X mu hm) => x [hx hAway].
have hRx j : rem j x.
  elim: j => [//|j hj]; rewrite eRem; split=> // hKx.
  by apply: hAway; exists j.
exact: hRx i.+1.
Qed.
End NuBoundaryDensityCompactCores.
