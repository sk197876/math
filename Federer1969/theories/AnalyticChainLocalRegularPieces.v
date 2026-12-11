(** Federer (1969), 4.2.28, p. 434. Isolate the corrected
    regular strata on open sets. All removed sets together
    have zero Hausdorff measure in the current degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  FiniteAnalyticVarietyUP FiniteAnalyticVarietyRestriction
  FiniteAnalyticVarietyRelativeClosed FiniteAnalyticVarietyBoundary
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticContainment
  FunctionalAnalyticManifold AnalyticSubmanifoldUP
  SubmanifoldCountablyRectifiable CountablyRectifiableHigherDegreeNull
  AnalyticFiniteStratificationUP SetGermUP HausdorffMeasure
  MeasureUP MeasureAlmostBasic AnalyticChainStratumCalculus
  AnalyticChainOrientationField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticRegularPieces.
Variable R : realType.
Variables n m mu : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation IT := (inner_metric_space hB).
Local Notation J := [the finType of 'I_mu].
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hm := (@hausdorff_measure_is_measure R IT m).
Local Notation variety := (@is_finite_analytic_variety R X NX hNX).
Variables (U0 S0 U : set X) (S G : J -> set X).
Variables (alpha beta : @set_germ_space XT 0) (d : nat).
Hypothesis hStrat : @is_analytic_finite_stratification
  R n alpha beta d U0 S0 mu (fun _ => U) S G.
Hypotheses (hU : @open XT U) (hUU0 : U `<=` U0) (hd : (d <= m)%N).
Hypothesis hVar0 : variety U0 S0.
Hypotheses (hNull0 : H (U `&` S0) = 0%E) (hNullG : forall i, H (G i) = 0%E).
(** Source for [later]: the indices removed from a regular
    stratum by the published correction to Federer 4.2.28,
    p. 434, line 9. *)
Local Definition later (i : J) : set J := [set k | (i < k)%N].
Local Notation Later i := (later i).
Local Notation GAll := (\bigcup_j G j).
Local Notation Reg i := (S i `\` (\bigcup_(j in Later i) G j)).

(** Source for [analytic_chain_strata_pairwise_disjoint]:
    use the corrected avoidance of all earlier strata in
    Federer 3.4.8(11), as used in 4.2.28, p. 434. *)
Lemma analytic_chain_strata_pairwise_disjoint i k x :
  S i x -> S k x -> i = k.
Proof.
move=> hi hk; apply/val_inj; apply/eqP; rewrite eqn_leq.
apply/andP; split.
- rewrite leqNgt; apply/negP=> hki.
  apply: (@analytic_stratification_disjoint
    _ _ _ _ _ _ _ _ _ _ _ hStrat i x hi).
  right; by exists k.
rewrite leqNgt; apply/negP=> hik.
apply: (@analytic_stratification_disjoint _ _ _ _ _ _ _ _ _ _ _ hStrat k x hk).
right; by exists i.
Qed.

(** Source for [analytic_chain_stratum_later_cut]: the corrected
    component used on p. 434 removes the later G_j. Earlier
    exceptions are disjoint from the current stratum. *)
Lemma analytic_chain_stratum_later_cut i :
  Reg i = S i `\` GAll.
Proof.
apply/seteqP; split=> x [hx hn]; split=> //.
- move=> [k _ hk].
  case: (ltnP i k)=> hik; first by apply: hn; exists k.
  have [h0 | [l hl hxL]] := analytic_stratification_boundary_earlier
    hStrat hk.
  + apply: (@analytic_stratification_disjoint
      _ _ _ _ _ _ _ _ _ _ _ hStrat i x hx).
    by left.
  have hli : (l < i)%N := leq_trans hl hik.
  apply: (@analytic_stratification_disjoint
    _ _ _ _ _ _ _ _ _ _ _ hStrat i x hx).
  right; by exists l.
move=> [k _ hk]; apply: hn; by exists k.
Qed.

(** Source for [analytic_chain_stratum_later_variety]:
    the removed union in the correction to Federer 4.2.28,
    p. 434 is a finite analytic variety on the common ball. *)
Lemma analytic_chain_stratum_later_variety i :
  variety U (\bigcup_(j in Later i) G j).
Proof.
pose E (j : J) := if (i < j)%N then G j else set0.
have e : (\bigcup_(j in Later i) G j) = \bigcup_j E j.
  apply/seteqP; split=> x.
  - move=> [j hij hx]; exists j=> //.
    have hPos : (i < j)%N := hij.
    by rewrite /E hPos.
  move=> [j _]; rewrite /E; case: ifP=> // hij hx.
  by exists j.
rewrite e.
apply: (@analytic_chain_stratum_variety_finite_union R n U J E hU) => j.
rewrite /E; case: ifP=> _.
- exact: analytic_stratification_boundary_analytic hStrat j.
exact: (@finite_analytic_variety_domain_empty R X NX hNX U hU).
Qed.

(** Source for [analytic_chain_local_regular_pieces]: off the
    exceptional Hausdorff-null carrier in Federer 4.2.28,
    p. 434, each remaining top-dimensional stratum is
    relatively closed and isolated from all other strata. *)
Theorem analytic_chain_local_regular_pieces :
  exists k : J -> nat,
    (forall i, (k i <= m)%N /\
      @is_functional_analytic_submanifold R n (k i) U (S i)) /\
    exists (L : set X) (O : J -> set X),
      L `<=` U /\ H L = 0%E /\ (U `&` S0) `<=` L /\
      @open XT (U `\` L) /\
      (forall i, G i `<=` L) /\
      (forall i, (k i < m)%N -> S i `<=` L) /\
      (forall i, k i = m ->
        @is_functional_analytic_submanifold R n m U (Reg i) /\
        @open XT (O i) /\ O i `<=` (U `\` L) /\
        Reg i = O i `&` @closure XT (S i) /\
        (forall j, j <> i -> (O i `&` S j) = set0) /\
        Reg i = S i `&` (U `\` L)).
Proof.
have [k hK] := choice (analytic_stratification_functional hStrat).
exists k.
have hS i := (hK i).2.
have hKM i : (k i <= m)%N := leq_trans (hK i).1 hd.
split; first by move=> i; split.
have hSU i x : S i x -> U x := fun hx =>
  (functional_analytic_domain_containment (hS i)) x hx.
have [C0 [hC0 eC0]] := finite_analytic_variety_relative_closed_form hVar0.
have hCG' i := finite_analytic_variety_relative_closed_form
  (analytic_stratification_boundary_analytic hStrat i).
have [CG hCG] := choice hCG'.
pose Small := [set i : J | (k i < m)%N].
pose Cg := \bigcup_i CG i.
pose Clow := \bigcup_(i in Small) @closure XT (S i).
pose C := C0 `|` (Cg `|` Clow).
pose L := U `&` C.
have hCg : @closed XT Cg.
  apply: (closed_bigcup (@finite_finset J setT)) => i _.
  exact: (hCG i).1.
have hClow : @closed XT Clow.
  apply: (closed_bigcup (@finite_finset J Small)) => i _.
  exact: closed_closure.
have hC : @closed XT C := closedU hC0 (closedU hCg hClow).
have eO : U `\` L = U `&` ~` C.
  apply/seteqP; split=> x [hUx hN]; split=> //.
  - move=> hCx; exact: hN (conj hUx hCx).
  by move=> [_ hCx]; exact: hN hCx.
have hO : @open XT (U `\` L) by rewrite eO; exact: openI hU (closed_openC hC).
have hL0 : U `&` S0 `<=` L.
  move=> x [hUx hx]; split=> //; left.
  have hx' : (U0 `&` C0) x by rewrite -eC0.
  exact: hx'.2.
have hLG i : G i `<=` L.
  move=> x hx; have hx' : (U `&` CG i) x by rewrite -(hCG i).2.
  split; first exact hx'.1.
  right; left; exists i=> //; exact: hx'.2.
have hLL i : (k i < m)%N -> S i `<=` L.
  move=> hLow x hx; split; first exact: hSU i x hx.
  right; right; exists i=> //; exact: subset_closure hx.
have hSN i : (k i < m)%N -> H (S i) = 0%E.
  move=> hLow.
  apply: (@countably_rectifiable_higher_degree_null R n (k i) m _ hLow).
  apply: (@submanifold_countably_rectifiable R n (k i) 1%N _ (leqnn 1)).
  exact: analytic_submanifold_class_one
    (functional_analytic_submanifold_analytic (hS i)).
have hGAll : H GAll = 0%E :=
  @measure_null_countable_union R IT [the choiceType of 'I_mu] H hm
    (@setT 'I_mu) G (countableP (@setT 'I_mu)) (fun i _ => hNullG i).
have hSL : H (\bigcup_(i in Small) S i) = 0%E :=
  @measure_null_countable_union R IT [the choiceType of 'I_mu] H hm
    Small S (countableP Small) (fun i hi => hSN i hi).
have hNL : H L = 0%E.
  apply: (@measure_null_subset R IT H hm L
    ((U `&` S0) `|` (GAll `|` (\bigcup_(i in Small) S i)))).
  - move=> x [hUx [hC0x | [[i _ hx] | [i hi hx]]]].
    + left; split=> //; rewrite eC0; split=> //; exact: hUU0 x hUx.
    + right; left; exists i=> //; rewrite (hCG i).2; by split.
    have [hSi|hGi] := analytic_stratification_boundary hStrat
      (conj hUx hx).
    + right; right; by exists i.
    right; left; by exists i.
  exact: (@measure_null_union R IT H hm (U `&` S0)
    (GAll `|` (\bigcup_(i in Small) S i)) hNull0
    (@measure_null_union R IT H hm GAll _ hGAll hSL)).
pose Other i := \bigcup_(j in [set j : J | j != i]) @closure XT (S j).
pose O i := (U `\` L) `&` ~` Other i.
exists L, O.
split; first by move=> x [].
split=> //; split=> //; split=> //; split=> //; split=> //.
move=> i hTop.
split.
- have hFunctional : @is_functional_analytic_submanifold R n m U (S i)
    by rewrite -hTop.
  have [f [g hP]] := (@functional_analytic_presentation_exists R n m U (S i)).1
    hFunctional.
  have [h hP'] := @analytic_chain_stratum_remove_variety R n m U (S i)
    (\bigcup_(j in Later i) G j) f g hP
    (analytic_chain_stratum_later_variety i).
  exact: (@functional_analytic_presentation_exists R n m U (Reg i)).2
    (ex_intro _ f (ex_intro _ (fun x => g x * h x) hP')).
split.
- rewrite /O; apply: (@openI XT _ _ hO); apply: closed_openC.
  apply: (closed_bigcup (@finite_finset J [set j : J | j != i])) => j _.
  exact: closed_closure.
split; first by move=> x [].
have hNoL x : Reg i x -> ~ L x.
  move=> hReg [hUx hCx].
  have hR : (S i `\` GAll) x by rewrite -analytic_chain_stratum_later_cut.
  have [hx hNoG] := hR.
  apply: (@analytic_stratification_disjoint
    _ _ _ _ _ _ _ _ _ _ _ hStrat i x hx).
  case: hCx=> [hxC | [[j _ hj] | [j hj hCl]]].
  - left; rewrite eC0; split=> //; exact: hUU0 x hUx.
  - exfalso; apply: hNoG; exists j=> //; rewrite (hCG j).2; by split.
  have [hSj | hGj] := analytic_stratification_boundary hStrat
    (conj hUx hCl).
  - have hji := analytic_chain_strata_pairwise_disjoint hx hSj.
    have hj' : (k j < m)%N := hj.
    exfalso; by rewrite -hji hTop ltnn in hj'.
  exfalso; apply: hNoG; by exists j.
split; last first.
- split.
  + move=> j hJI; apply/seteqP; split; last by move=> x [].
    move=> x [[_ hNo] hx]; exfalso; apply: hNo.
    exists j; first exact/eqP.
    exact: subset_closure hx.
  apply/seteqP; split=> x.
  + move=> hx; have hn := hNoL x hx.
    rewrite analytic_chain_stratum_later_cut in hx.
    by split; [exact hx.1 | split=> //; exact: hSU i x hx.1].
  move=> [hx [_ hn]]; rewrite analytic_chain_stratum_later_cut.
  split=> //; move=> [j _ hj]; exact: hn (@hLG j x hj).
apply/seteqP; split=> x.
- move=> hReg; have hReg' := hReg.
  rewrite analytic_chain_stratum_later_cut in hReg'.
  have [hx hNoG] := hReg'.
  have hUx := hSU i x hx.
  split; last exact: subset_closure hx.
  split; first exact: conj hUx (hNoL x hReg).
  move=> [j hj hCl].
  have [hSj | hGj] := analytic_stratification_boundary hStrat
    (conj hUx hCl).
  - apply: (negP hj); apply/eqP.
    exact: analytic_chain_strata_pairwise_disjoint hSj hx.
  apply: hNoG; by exists j.
move=> [[[hUx hNo] _] hCl].
rewrite analytic_chain_stratum_later_cut.
split.
- have [hSi | hGi] := analytic_stratification_boundary hStrat
    (conj hUx hCl); first exact hSi.
  exfalso; exact: hNo (@hLG i x hGi).
move=> [j _ hj]; exact: hNo (@hLG j x hj).
Qed.
End AnalyticRegularPieces.
