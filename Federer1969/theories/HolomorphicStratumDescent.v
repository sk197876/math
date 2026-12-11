(** Federer (1969), 4.2.29, p. 435. The exact support
    comparison by descending strata in real paired coordinates.
    This step uses locally rectifiable currents throughout and
    preserves the zero boundary on the original common ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP EuclideanSubmanifoldUP CurrentCoefficientNorms
  CurrentSpaces CurrentEvaluation CurrentBoundary CurrentSupportGeometry
  CurrentSupportAgreement CurrentSupportLinearUnion
  IntegralCurrentClassesUP IntegralCurrentLocalClasses HausdorffMeasure
  TopologicalGroupUP DeformationTheoremCube SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP AnalyticChainLocalSupportNull
  AnalyticChainLocalComparison HolomorphicStratumComparison
  HolomorphicStratumOpenPrefix HolomorphicStratumDescendingSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicStratumDescent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j N : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation XI := (inner_metric_space hB).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm
  R h2 n m)).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation C := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation DT := (@current_test_space R h2 n W hW j).
Local Notation testSpt := (@current_test_support R h2 n j W hW).
Local Notation bd := (@current_boundary R h2 n j W hW).
Local Notation sptBd T := (@current_support R h2 n W hW j (bd T)).
Local Notation action := (@current_value R h2 n W hW j).
Local Notation Rect := (@is_locally_rectifiable_current R h2 n W hW m).
Variable V : set X.
Hypotheses (hV : @open XT V) (hVW : V `<=` W) (hmn : (m <= n)%N).
Variable S : 'I_N -> set X.
Local Notation prior r := (\bigcup_(i in [set i : 'I_N | (i<r)%N]) S i).
Hypotheses (hSV : forall i, S i `<=` V)
  (hApart : forall i j x, S i x -> S j x -> i = j)
  (hFront : forall i, V `&` @closure XT (S i) `<=` S i `|` prior i).
Variable regular : pred 'I_N.
Hypothesis hSmall : forall i, ~~ regular i -> @hausdorff_measure R XI m (S i)
  = 0%E.
Local Notation J := [the finType of {i : 'I_N | regular i}].
Variable F : J -> finType.
Variable a : forall i : J, F i -> X.
Local Notation B i w := (@connected_component XT (S (val i)) (@a i w)).
Variable zeta : forall (i : J) (w : F i), set_type ((B i w) : set XT) -> VT.
Variable Q : forall i : J, F i -> C.
Hypothesis hMan : forall i : J, @is_euclidean_submanifold R n m 1%N (S (val i)).
Hypothesis ha : forall (i : J) (w : F i), S (val i) (@a i w).
Hypothesis hDisj : forall (i : J) (u v : F i) x, B i u x -> B i v x -> u = v.
Hypothesis hCover : forall i : J, S (val i) = \bigcup_(w : F i) B i w.
Hypothesis hQ : forall (i : J) (w : F i),
  @is_submanifold_orienting_field R h2 n m (B i w) (@zeta i w) /\
  @is_submanifold_orientation_current R h2 n m W hW (B i w) (@zeta i w) (@Q i
  w) /\
  Rect (@Q i w) /\ spt (@Q i w) `<=` @closure XT (B i w) /\
  sptBd (@Q i w) `<=` W `\` V.
Local Notation I := [the finType of {i : J & F i}].
Local Notation dim i := (val (val (tag i)) : nat).
Local Notation blk i := (@Q (tag i) (tagged i)).

(** Source for [holomorphic_stratum_good]: the support condition for the
  descending stratum induction, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Definition holomorphic_stratum_good (P : C) :=
  Rect P /\ forall psi : DT, testSpt psi `<=` V -> action (bd P) psi = 0.
Local Notation Good := holomorphic_stratum_good.

(** Source for [holomorphic_stratum_good_boundary]: the boundary support
  condition in that induction, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma holomorphic_stratum_good_boundary P :
  (forall psi : DT, testSpt psi `<=` V -> action (bd P) psi = 0) <->
  sptBd P `<=` W `\` V.
Proof.
split.
- move=> hf.
  have h := @current_support_difference_agreement R h2 n j W hW
    (bd P) 0 V hV.
  rewrite subr0 in h; apply: h=> psi hPsi.
  by rewrite hf // linear0 hom_zeroE.
move=> hf psi hPsi.
apply: (@current_test_disjoint_support_zero R h2 n j W hW (bd P) psi).
by move=> x hx hTest; exact: (hf x hx).2 (hPsi x hTest).
Qed.

(** Source for [holomorphic_stratum_good_subgroup]: addition and subtraction
  of the currents in that induction, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma holomorphic_stratum_good_subgroup :
  is_subgroup (fun P T : C => P+T) (fun P => -P) 0 Good.
Proof.
have hRect := @locally_rectifiable_current_subgroup R h2 n m W hW.
constructor.
- split; first exact: subgroup_unit hRect.
  by move=> psi _; rewrite (linear0 bd) (linear0 action) hom_zeroE.
- move=> P T [hP hPb] [hT hTb]; split; first exact: subgroup_mul hRect _ _ hP
  hT.
  move=> psi hPsi.
  by rewrite (linearD bd) (linearD action) hom_addE hPb // hTb // addr0.
move=> P [hP hPb]; split; first exact: subgroup_inv hRect _ hP.
move=> psi hPsi.
rewrite (linearN bd) (linearN action).
change (- action (bd P) psi = 0).
by rewrite hPb // oppr0.
Qed.

(** Source for [holomorphic_descending_strata_comparison]:
    the genuine finite current identity in Federer 4.2.29,
    p. 435 on the common open ball, prior to the exact
    variation and positive-sign conclusions. *)
Theorem holomorphic_descending_strata_comparison (T : C) :
  Rect T -> sptBd T `<=` W `\` V -> spt T `&` V `<=` prior N ->
  exists k : I -> int, spt (T - \sum_i (k i)%:~R *: blk i) `<=` W `\` V.
Proof.
move=> hTRect hTBd hTSup.
have hGood : Good T := conj hTRect ((holomorphic_stratum_good_boundary T).2
  hTBd).
have hRange : (0 < m <= n)%N by apply/andP; split.
apply: (@holomorphic_descending_strata_sum R h2 n m W hW V N S I
  (fun i => dim i) (fun i => blk i) Good T _ hGood hTSup).
  move=> r hr P hPG hSup.
  pose i : 'I_N := Ordinal hr.
  have [O [hO [hOV [hSO hOIsol]]]] := @holomorphic_stratum_open_prefix
    XT N V hV S hSV hApart hFront i.
  have hOW := subset_trans hOV hVW.
  have hPOnO : spt P `&` O `<=` S i.
    move=> x [hxP hxO]; exact: (@hOIsol x (conj hxO (@hSup x (conj hxP (@hOV
  x hxO))))).
  have hFinish (Y : C) : spt Y `&` V `<=` prior r.+1 -> spt Y `<=` W `\` O ->
      spt Y `&` V `<=` prior r.
    move=> hY hYO x [hxY hxV].
    have [l hl hxL] := @hY x (conj hxY hxV).
    have hl' : (l <= r)%N := hl.
    move: hl'; rewrite leq_eqVlt=> /orP [/eqP e | hLt].
    - have e' : l = i by apply: val_inj; exact e.
      rewrite e' in hxL.
      exfalso; exact: (@hYO x hxY).2 (@hSO x hxL).
    by exists l.
  case hrReg: (regular i).
  - pose t : J := Sub i hrReg.
    have hPBd := (holomorphic_stratum_good_boundary P).1 hPG.2.
    have hPNoB : sptBd P `<=` W `\` S i.
      by move=> x hx; have [hxW hNo] := @hPBd x hx; split=> //;
        move=> hxS; exact: hNo (@hSV i x hxS).
    have hClO : O `&` @closure XT (S i) `<=` S i.
      move=> x [hxO hxCl].
      have [hxS | hxOld] := @hFront i x (conj (@hOV x hxO) hxCl); first exact
  hxS.
      apply: (@hOIsol x); split; first exact hxO.
      have [l hl hxL] := hxOld.
      by exists l; [exact: ltnW hl | exact hxL].
    have hLaws w : @is_submanifold_orienting_field R h2 n m (B t w) (@zeta t
  w) /\
        @is_submanifold_orientation_current R h2 n m W hW (B t w) (@zeta t w)
  (@Q t w) /\
        Rect (@Q t w) /\ spt (@Q t w) `<=` @closure XT (B t w).
      have [hZ [hAct [hR [hSP _]]]] := @hQ t w.
      by do 3 (split=> //).
    have [c hc] := @holomorphic_regular_stratum_comparison R h2 n j W hW O
      (S i) (F t) (@a t) (@zeta t) (@Q t) (@ha t) (@hMan t) hO hOW hSO
      hClO (@hCover t) (@hDisj t) hLaws P hmn hPG.1 hPNoB hPOnO.
    pose k : I -> int := untag 0%Z c.
    have eSum : \sum_(w | dim w == r) (k w)%:~R *: blk w =
        \sum_(w : F t) (c w)%:~R *: @Q t w.
      have ePred (w : I) : (dim w == r) = (tag w == t).
        by rewrite -!val_eqE.
      have eIdx : (\sum_(w | dim w == r) (k w)%:~R *: blk w) =
          \sum_(w | tag w == t) (k w)%:~R *: blk w.
        exact: eq_bigl ePred.
      rewrite eIdx.
      pose F0 (l : J) (w : F l) := (k (Tagged F w))%:~R *: @Q l w.
      have e : (\sum_(l | l == t) \sum_(w : F l) F0 l w) =
          \sum_(w : I | (tag w == t) && true) F0 (tag w) (tagged w).
        exact: sig_big_dep.
      have he : \sum_(w | tag w == t) (k w)%:~R *: blk w =
          \sum_(l | l == t) \sum_(w : F l) F0 l w.
        rewrite e; apply: eq_big=> [w | w _].
        - by rewrite andbT.
        by case: w.
      rewrite he big_pred1_eq; apply: eq_bigr=> w _.
      have eK : k (Tagged F w) = c w.
        exact: (@untagE J F int 0%Z t c (Tagged F w) (erefl t)).
      by rewrite /F0 eK.
    exists k; split.
    + have hG := holomorphic_stratum_good_subgroup.
      have hSum : Good (\sum_(w | dim w == r) (k w)%:~R *: blk w).
        apply: big_ind.
        - exact: subgroup_unit hG.
        - by move=> A B hA hB'; exact: subgroup_mul hG _ _ hA hB'.
        move=> w _; have [_ [_ [hR [_ hb]]]] := @hQ (tag w) (tagged w).
        exact: (@deformation_subgroup_intmul R C Good (blk w) (k w) hG
          (conj hR ((holomorphic_stratum_good_boundary (blk w)).2 hb))).
      change (Good (P + (- \sum_(w | dim w == r) (k w)%:~R *: blk w))).
      have hNeg := @subgroup_inv C (fun A B : C => A+B) (fun A => -A) 0 Good
  hG _ hSum.
      exact (@subgroup_mul C (fun A B : C => A+B) (fun A => -A) 0 Good hG
        P _ hPG hNeg).
    apply: hFinish; last by rewrite eSum.
    move=> x [hxDiff hxV].
    apply: contrapT=> hNot.
    pose U := \sum_(w | dim w == r) (k w)%:~R *: blk w.
    have hNoU : ~ spt U x.
      apply: analytic_chain_local_sum_absent=> w /eqP hDim hSpt.
      have hClB := (@hQ (tag w) (tagged w)).2.2.2.1 x hSpt.
      have hBI := @connected_component_sub XT (S (val (tag w))) (@a (tag w)
  (tagged w)).
      have hxCl := @closureS XT _ _ hBI x hClB.
      have [hxS | [l hl hxL]] := @hFront (val (tag w)) x (conj hxV hxCl).
      - apply: hNot; exists (val (tag w)); last exact hxS.
        by change (is_true ((dim w < r.+1)%N)); rewrite hDim ltnSn.
      apply: hNot; exists l; last exact hxL.
      change (is_true ((l < dim w)%N)) in hl.
      change (is_true ((l < r.+1)%N)).
      move: hl; rewrite hDim; exact: ltnW.
    have hNoP : ~ spt P x by move=> hp; exact: hNot (@hSup x (conj hp hxV)).
    have e : P-U = (-1) *: U + P by rewrite scaleN1r addrC.
    change (spt (P-U) x) in hxDiff; rewrite e in hxDiff.
    have [h | h] := @current_support_linear_union R h2 n m W hW (-1) U P x
  hxDiff.
    + exact: hNoU h.
    exact: hNoP h.
  exists (fun _ => 0%Z); rewrite big1 ?subr0; last by move=> w _; rewrite
  mulr0z scale0r.
  split; first exact hPG.
  apply: (@hFinish P hSup).
  have hFlat := locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat hPG.1).
  exact (@analytic_chain_local_support_hausdorff_null R h2 n m W hW P O
    (S i) hRange hFlat hO hOW hPOnO (@hSmall i (negbT hrReg))).
by move=> i; exact: valP (val (tag i)).
Qed.
End HolomorphicStratumDescent.
