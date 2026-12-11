(** Federer (1969), 4.2.15, p. 412, lines 14--24, modulo nu on
    p. 431. Sum the modular replacements over a finite disjoint
    subfamily of the Vitali selection. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom NormDifferentialUP NormOpenDomainLaws
  InnerNorm RealNormUP HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  CurrentDomain
  CurrentSpaces SmoothCompactSet IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentNegate FlatChainsModNuCongruence FlatChainsModNuSize
  FlatChainsModNuMass FlatChainsModNuSplit NuDeformationMassZero
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure
  NuBoundaryDensitySplits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityFiniteReplacement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation gif := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation VV := (@nu_variation R h2 n Full hFull nu m).
Local Notation splitW := (@nu_split_witness R h2 n Full hFull nu m).
Variable J : smooth_compact_set hNX Full.
Local Notation gifIn :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m J).
Local Notation Fnu := (@nu_flat_size R h2 n Full hFull J nu m).
Variable T : C.
Hypotheses (hTJ : gifIn T) (hMT : (Mnu T < +oo)%E).
Local Notation mu := (VV T).
Variable Q S : set UT -> C.
Variable eta : R.
Hypothesis he : 0 <= eta.

(** Source for [nu_boundary_density_finite_replacement]: the mass deficit
    of the disjoint replacements in Federer 4.2.15, p. 412, already
    holds on each finite subfamily. *)
Lemma nu_boundary_density_finite_replacement (A : seq (set UT)) :
  uniq A ->
  (forall B D : set UT, B \in A -> D \in A -> B <> D -> B `&` D = set0) ->
  (forall B : set UT, B \in A -> forall P, gif P -> (Mnu P < +oo)%E ->
    measure_measurable (VV P) B) ->
  (forall B : set UT, B \in A ->
    splitW B T (Q B) /\ gifIn (Q B) /\ gifIn (S B) /\
    (Mnu (S B) <= (fine (mu B) / 4)%:E)%E /\
    (Fnu (S B - Q B) <= (eta * fine (mu B))%:E)%E) ->
  exists P : C, gifIn P /\
    (Mnu P <= mu (~` \bigcup_(B in [set B | B \in A]) B) +
      ((\sum_(B <- A) fine (mu B)) / 4)%:E)%E /\
    (Fnu (P - T) <= (eta * \sum_(B <- A) fine (mu B))%:E)%E /\
    mu (\bigcup_(B in [set B | B \in A]) B) = (\sum_(B <- A) fine (mu B))%:E.
Proof.
move=> hA hDisj hM hQS.
have hT : gif T by exists J.
have [hm [_ ht]] := nu_variation_total hT hMT.
have hV B : mu B = (fine (mu B))%:E.
  symmetry; rewrite fineK // ge0_fin_numE ?measure_nonnegative //.
  by apply: le_lt_trans (measure_mono hm (subsetT _)) _; rewrite ht.
pose Aset (l : seq (set UT)) := \bigcup_(B in [set B | B \in l]) B.
have eSet B l : Aset (B :: l) = B `|` Aset l.
  apply/seteqP; split.
    move=> x [D hD hx]; have : D \in B :: l := hD.
    rewrite in_cons; case/orP=> [/eqP e|hDl].
      by left; rewrite -e.
    by right; exists D.
  move=> x [hx|[D hD hx]].
    exists B=> //; change (B \in B :: l).
    by rewrite in_cons eqxx.
  exists D=> //; change (D \in B :: l).
  by rewrite in_cons hD orbT.
have hA0 : Aset [::] = set0.
  apply/seteqP; split=> // x [B hB _].
  by have : B \in [::] := hB; rewrite in_nil.
have hFm l : (forall B : set UT, B \in l -> B \in A) -> uniq l ->
    (forall P : C, gif P -> (Mnu P < +oo)%E ->
      measure_measurable (VV P) (Aset l)) /\
    splitW (Aset l) T (\sum_(B <- l) Q B) /\
    mu (Aset l) = (\sum_(B <- l) fine (mu B))%:E.
  elim: l=> [|B l ih] hsub.
    rewrite hA0 !big_nil; move=> _; split.
      move=> P hP hMP.
      exact: measure_measurable_empty (nu_variation_total hP hMP).1.
    split; last exact: measure_empty hm.
    have h0 : gif 0 by exists J; exact: integral_flat_current_zero_supported.
    have hM0 : (Mnu 0 < +oo)%E by rewrite nu_deformation_zero_mass ltry.
    have [hm0 [_ ht0]] := nu_variation_total h0 hM0.
    have hV0 D' : (VV 0 D' = 0)%E.
      apply/eqP; rewrite eq_le (measure_nonnegative hm0) andbT.
      apply: le_trans (measure_mono hm0 (subsetT _)) _.
      by rewrite ht0 nu_deformation_zero_mass.
    split=> //; split=> //; rewrite subr0; split.
      by move=> D'; rewrite hV0 add0e.
    by rewrite hV0 measure_empty.
  move=> /andP [hNot hUniq].
  have hB := hsub B (mem_head _ _).
  have hSub D : D \in l -> D \in A.
    by move=> hD; apply: hsub; rewrite in_cons hD orbT.
  have [hU [hSplit hSum]] := ih hSub hUniq.
  have hDis : Aset l `&` B = set0.
    apply/seteqP; split=> // x [[D hD hx] hxB].
    have hNe : D <> B.
      move=> e; apply: (negP hNot).
      by rewrite -e.
    have : (D `&` B) x by split.
    by rewrite (hDisj D B (hSub D hD) hB hNe).
  rewrite eSet !big_cons.
  split.
    move=> P hP hMP.
    exact: (measure_measurable_union (nu_variation_total hP hMP).1
      (hM B hB P hP hMP) (hU P hP hMP)).
  split.
    rewrite setUC addrC.
    exact: (nu_boundary_density_disjoint_split_union hT hMT hDis
      (hM B hB) hSplit (hQS B hB).1).
  have e0 : Aset l `\` B = Aset l.
    apply/seteqP; split=> [x [] //|x hx]; split=> // hb.
    have : (Aset l `&` B) x by split.
    by rewrite hDis.
  have hmUB := hM B hB T hT hMT (B `|` Aset l).
  have e1 : (B `|` Aset l) `&` B = B.
    by apply/seteqP; split=> [x [_ h] //|x h]; split=> //; left.
  have e2 : (B `|` Aset l) `\` B = Aset l.
    apply/seteqP; split.
      move=> x [[hx|hx] hn]; [exact: False_ind _ (hn hx)|exact: hx].
    move=> x hx; have h : (Aset l `\` B) x by rewrite e0.
    by split; [right|exact: h.2].
  rewrite e1 e2 in hmUB.
  by rewrite EFinD -hV -hSum.
have [hUmeas [hPart hSum]] := hFm A (fun _ h => h) hA.
pose q := \sum_(B <- A) Q B.
pose s := \sum_(B <- A) S B.
pose p := T - q + s.
have hQfinite l : (forall B : set UT, B \in l -> B \in A) ->
    gifIn (\sum_(B <- l) Q B).
  elim: l=> [|B l ih] hsub.
    rewrite big_nil; exact: integral_flat_current_zero_supported.
  rewrite big_cons; apply: integral_flat_current_add_supported.
    exact: (hQS B (hsub B (mem_head _ _))).2.1.
  by apply: ih=> D hD; apply: hsub; rewrite in_cons hD orbT.
have hqJ := hQfinite A (fun _ h => h).
have hSfinite l : (forall B : set UT, B \in l -> B \in A) ->
    gifIn (\sum_(B <- l) S B) /\
    (Mnu (\sum_(B <- l) S B) <= (\sum_(B <- l) (fine (mu B) / 4)%:E))%E.
  elim: l=> [|B l ih] hsub.
    rewrite !big_nil nu_deformation_zero_mass; split; last exact: lexx.
    exact: integral_flat_current_zero_supported.
  have hB := hsub B (mem_head _ _).
  have hSJ := (hQS B hB).2.2.1.
  have hSg : gif (S B) by exists J.
  have [hG hI] := ih (fun D hD => hsub D (ltac:(by rewrite in_cons hD orbT))).
  have hGg : gif (\sum_(B <- l) S B) by exists J.
  rewrite !big_cons; split.
    exact: integral_flat_current_add_supported hSJ hG.
  have hAdd := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu m
    (S B) (\sum_(D <- l) S D) hSg hGg.
  apply: le_trans hAdd _.
  exact: leeD (hQS B hB).2.2.2.1 hI.
have [hsJ hS0] := hSfinite A (fun _ h => h).
have hTJq := integral_flat_current_subtract_supported hTJ hqJ.
have hp := integral_flat_current_add_supported hTJq hsJ.
exists p; split; first exact hp.
split; last split; last exact hSum.
  have hGifZ : gif (T - q) by exists J.
  have hGifS : gif s by exists J.
  rewrite sumEFin in hS0.
  have eS0 : \sum_(B <- A) (fine (mu B) / 4) = (\sum_(B <- A) fine (mu B)) / 4.
    by rewrite mulr_suml.
  rewrite eS0 in hS0.
  have hAdd := @federer_4_2_26_mass_subadditive R h2 n Full hFull nu m
    (T - q) s hGifZ hGifS.
  apply: le_trans hAdd _.
  rewrite (nu_boundary_density_split_complement_mass hT hMT hPart hUmeas).
  exact: leeD (lexx _) hS0.
have eP : p - T = \sum_(B <- A) (S B - Q B).
  have ep : p - T = s - q.
    by rewrite /p -[T - q + s]addrA addrAC subrr add0r addrC.
  by rewrite ep /s /q big_split /= sumrN.
rewrite eP [eta * _]mulr_sumr -sumEFin.
suff h : forall l : seq (set UT), (forall B : set UT, B \in l -> B \in A) ->
    (Fnu (\sum_(B <- l) (S B - Q B)) <=
      \sum_(B <- l) (eta * fine (mu B))%:E)%E.
  exact: (h A (fun _ hx => hx)).
move=> l; elim: l=> [|B l ih] hsub; first by rewrite !big_nil nu_flat_size_zero.
have hB := hsub B (mem_head _ _).
have hI := ih (fun D hD => hsub D (ltac:(by rewrite in_cons hD orbT))).
rewrite !big_cons.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu J m _ _) _.
exact: leeD (hQS B hB).2.2.2.2 hI.
Qed.
End NuBoundaryDensityFiniteReplacement.
