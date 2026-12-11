(** Federer (1969), 4.2.26, pp. 423-424: the flat norm modulo nu.
    "Whenever nu is a nonnegative integer, U is an open subset of R^n,
    K is a compact subset of U and T in F_(m,K)(U) we define F^nu_K(T)
    as the infimum of the set of numbers M(R) + M(S) corresponding to
    all R in R_(m,K)(U), S in R_(m+1,K)(U) and Q in F_(m,K)(U) with
    T = R + boundary S + nu Q."  Here F_(m,K)(U) is the group of
    integral flat chains (script F) of 4.1.24.  The infimum is taken in
    the extended reals over all currents T, and is finite exactly on
    F_(m,K)(U).  The file proves: the choice of Q in I_(m,K)(U) and its
    consequence for T in I_(m,K)(U) (p. 423), subadditivity and
    evenness (p. 423), F^nu_K <= F_K, and that F_(m,K)(U) cap {T:
    F^nu_K(T) = 0} is an additive subgroup equal to the F_K closure of
    nu F_(m,K)(U) (p. 424). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySquared
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentVariationSubadditive CurrentSliceFlatLength TopologicalGroupUP
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableCurrentNegate RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralFlatSizeUP
  IntegralFlatSizeSealed IntegralCurrentFlatDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_flat_sum_rearrange]: Federer 4.2.26, p. 423, adding
    two decompositions T_i = R_i + boundary S_i + nu Q_i term by term.
    Supporting lemma on abelian groups. *)
Lemma nu_flat_sum_rearrange (V:zmodType) (a b c a' b' c':V):
  a+b+c+(a'+b'+c')=a+a'+(b+b')+(c+c').
Proof. by rewrite addrACA (addrACA a). Qed.

Section NuFlatSize.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K:smooth_compact_set hNX U.
Variable nu:nat.
Local Notation C:=(fun d=>@current_space R h2 n U hU d).
Local Notation M:=(fun d=>@CurrentMass.value R h2 n d U hU).
Local Notation bd:=(fun d=>@current_boundary R h2 n d U hU).
Local Notation Rect:=(fun d=>
  @is_rectifiable_current_supported_in R h2 n d U hU K).
Local Notation IF:=(fun d=>
  @is_integral_flat_current_supported_in R h2 n U hU d K).
Local Notation Int:=(fun d=>
  @is_integral_current_supported_in R h2 n U hU d K).
Local Notation Size:=(fun d=>@IntegralFlatSize.value R h2 n d U hU K).

(** Source for [nu_flat_decomposition]: Federer 4.2.26, p. 423, the
    admissible triples: "R in R_(m,K)(U), S in R_(m+1,K)(U) and Q in
    F_(m,K)(U) with T = R + boundary S + nu Q".  Definition; Q is
    quantified existentially since only M(R) + M(S) enters. *)
Definition nu_flat_decomposition m (T A:C m) (S:C m.+1):Prop:=
  Rect m A/\Rect m.+1 S/\exists Q:C m,IF m Q/\T=A+bd m S+Q*+nu.

(** Source for [nu_flat_size]: Federer 4.2.26, p. 423, "F^nu_K(T) as
    the infimum of the set of numbers M(R) + M(S)" over the admissible
    triples.  Definition, as an extended real infimum over all currents
    T; it is +oo when T is not in F_(m,K)(U). *)
Definition nu_flat_size m (T:C m) : \bar R :=
  ereal_inf [set c | exists A S,nu_flat_decomposition T A S/\
    c=(M m A+M m.+1 S)%E].

(** Source for [nu_flat_size_lower]: Federer 4.2.26, p. 423, the
    infimum is a lower bound of every admissible M(R) + M(S).
    Supporting lemma. *)
Lemma nu_flat_size_lower m (T A:C m) (S:C m.+1):
  nu_flat_decomposition T A S->(nu_flat_size T<=M m A+M m.+1 S)%E.
Proof. by move=> h; apply: ereal_inf_lbound; exists A, S. Qed.

(** Source for [nu_flat_size_nonnegative]: Federer 4.2.26, p. 423, an
    infimum of sums of masses is nonnegative.  Supporting lemma. *)
Lemma nu_flat_size_nonnegative m (T:C m):(0<=nu_flat_size T)%E.
Proof.
apply: le_ereal_inf_tmp=> _ [A [S [_ ->]]].
by apply: adde_ge0; exact: current_mass_nonnegative.
Qed.

(** Source for [nu_flat_rect_natmul]: Federer 4.1.24, p. 380, R_(m,K)(U)
    is an additive group, hence closed under nu-fold sums; used for nu Q
    in 4.2.26, p. 423.  Supporting lemma. *)
Lemma nu_flat_rect_natmul d (Q:C d) k:Rect d Q->Rect d (Q*+k).
Proof.
move=> hQ; elim: k=> [|k ih].
  by rewrite mulr0n; exact: rectifiable_current_zero.
by rewrite mulrS; exact: rectifiable_current_add.
Qed.

(** Source for [nu_flat_integral_flat_natmul]: Federer 4.1.24, p. 381,
    F_(m,K)(U) is an additive group, so nu Q belongs to it.  Supporting
    lemma for 4.2.26, p. 423. *)
Lemma nu_flat_integral_flat_natmul d (Q:C d) k:IF d Q->IF d (Q*+k).
Proof.
move=> hQ; elim: k=> [|k ih].
  by rewrite mulr0n; exact: integral_flat_current_zero_supported.
by rewrite mulrS; exact: integral_flat_current_add_supported.
Qed.

(** Source for [nu_flat_mass_natmul]: Federer 4.1.7, p. 358, mass is a
    seminorm; M(nu Q) <= nu M(Q), used in 4.2.26, p. 423.  Supporting
    lemma. *)
Lemma nu_flat_mass_natmul d (Q:C d) k:(M d (Q*+k)%R<=k%:R%:E*M d Q)%E.
Proof.
elim: k=> [|k ih]; first by rewrite mulr0n current_mass_zero mul0e.
rewrite mulrS; apply: le_trans (current_mass_subadditive _ _) _.
rewrite -natr1 EFinD ge0_muleDl ?lee_fin // mul1e addeC.
exact: leeD2r.
Qed.

(** Source for [nu_flat_decomposition_rect]: Federer 4.2.26, p. 423,
    the choice Q = 0: every decomposition T = R + boundary S of 4.1.24
    is admissible.  Supporting lemma. *)
Lemma nu_flat_decomposition_rect m (T A:C m) (S:C m.+1):
  Rect m A->Rect m.+1 S->T=A+bd m S->nu_flat_decomposition T A S.
Proof.
move=> hA hS hT; split=> //; split=> //; exists 0; split.
  exact: integral_flat_current_zero_supported.
by rewrite mul0rn addr0.
Qed.

(** Source for [nu_flat_decomposition_add]: Federer 4.2.26, p. 423,
    sums of admissible triples are admissible; used for the displayed
    subadditivity.  Supporting lemma. *)
Lemma nu_flat_decomposition_add m (T1 A1 T2 A2:C m) (S1 S2:C m.+1):
  nu_flat_decomposition T1 A1 S1->nu_flat_decomposition T2 A2 S2->
  nu_flat_decomposition (T1+T2) (A1+A2) (S1+S2).
Proof.
move=> [hA1 [hS1 [Q1 [hQ1 e1]]]] [hA2 [hS2 [Q2 [hQ2 e2]]]].
split; first exact: rectifiable_current_add.
split; first exact: rectifiable_current_add.
exists (Q1+Q2); split; first exact: integral_flat_current_add_supported.
by rewrite e1 e2 raddfD mulrnDl nu_flat_sum_rearrange.
Qed.

(** Source for [nu_flat_decomposition_opp]: Federer 4.2.26, p. 423,
    negatives of admissible triples are admissible, so the
    pseudodistance is symmetric.  Supporting lemma. *)
Lemma nu_flat_decomposition_opp m (T A:C m) (S:C m.+1):
  nu_flat_decomposition T A S->nu_flat_decomposition (-T) (-A) (-S).
Proof.
move=> [hA [hS [Q [hQ e]]]].
split; first exact: rectifiable_current_negate.
split; first exact: rectifiable_current_negate.
exists (-Q); split.
  exact: (subgroup_inv (@integral_flat_current_subgroup_supported
    R h2 n U hU K m)).
by rewrite e raddfN mulNrn !opprD.
Qed.

(** Source for [nu_flat_size_le_integral_flat]: Federer 4.2.26, p. 423,
    with Q = 0 the defining infimum of F_K in 4.1.24, p. 382, is an
    upper bound: F^nu_K(T) <= F_K(T).  Supporting lemma. *)
Lemma nu_flat_size_le_integral_flat m (T:C m) (hT:IF m T):
  (nu_flat_size T<=(Size m T hT)%:E)%E.
Proof.
apply/lee_addgt0Pr=> e he.
have[A [S [hA [hS [hTe hc]]]]]:=integral_flat_size_approximate
  (IntegralFlatSize.laws R h2 n m U hU K T hT) he.
apply: le_trans (nu_flat_size_lower (nu_flat_decomposition_rect hA hS hTe)) _.
by rewrite -EFinD; exact: ltW.
Qed.

(** Source for [nu_flat_size_fin_num]: Federer 4.2.26, p. 423,
    F^nu_K(T) is a real number for T in F_(m,K)(U).  Supporting
    lemma. *)
Lemma nu_flat_size_fin_num m (T:C m):IF m T->nu_flat_size T\is a fin_num.
Proof.
move=> hT; rewrite ge0_fin_numE ?nu_flat_size_nonnegative //.
exact: le_lt_trans (nu_flat_size_le_integral_flat hT) (ltry _).
Qed.

(** Source for [nu_flat_size_approximate]: Federer 4.2.26, p. 423, the
    infimum is approached by admissible triples.  Supporting lemma. *)
Lemma nu_flat_size_approximate m (T:C m) (hT:IF m T) (e:R):0<e->
  exists A S,nu_flat_decomposition T A S/\
    (M m A+M m.+1 S<nu_flat_size T+e%:E)%E.
Proof.
move=> he.
have[c [A [S [hD ->]]] hc]:=lb_ereal_inf_adherent he (nu_flat_size_fin_num hT).
by exists A, S.
Qed.

(** Source for [federer_4_2_26_flat_size_subadditive]: Federer 4.2.26,
    p. 423, "F^nu_K(T_1 + T_2) <= F^nu_K(T_1) + F^nu_K(T_2) for T_1, T_2
    in F^nu_(m,K)(U)".  Direct formalisation; the printed range
    F^nu_(m,K)(U) is a misprint for F_(m,K)(U), since the factor group
    is defined only afterwards and F^nu_K is defined on F_(m,K)(U). *)
Theorem federer_4_2_26_flat_size_subadditive m (T1 T2:C m):
  IF m T1->IF m T2->
  (nu_flat_size (T1+T2)<=nu_flat_size T1+nu_flat_size T2)%E.
Proof.
move=> h1 h2'.
have e1:=fineK (nu_flat_size_fin_num h1).
have e2:=fineK (nu_flat_size_fin_num h2').
rewrite -e1 -e2; apply/lee_addgt0Pr=> e he.
have he2:0<e/2 by rewrite divr_gt0.
have[A1 [S1 [d1 c1]]]:=nu_flat_size_approximate h1 he2.
have[A2 [S2 [d2 c2]]]:=nu_flat_size_approximate h2' he2.
apply: le_trans (nu_flat_size_lower (nu_flat_decomposition_add d1 d2)) _.
apply: le_trans (leeD (current_mass_subadditive _ _)
  (current_mass_subadditive _ _)) _.
rewrite addeACA; apply: le_trans (ltW (lteD c1 c2)) _.
rewrite -e1 -e2 -!EFinD lee_fin; lra.
Qed.

(** Source for [nu_flat_size_opp]: Federer 4.2.26, p. 423, "the F^nu_K
    pseudodistance between T_1 and T_2 as F^nu_K(T_1 - T_2)" is
    symmetric: F^nu_K(-T) = F^nu_K(T).  Supporting lemma. *)
Lemma nu_flat_size_opp m (T:C m):nu_flat_size (-T)=nu_flat_size T.
Proof.
have h (T':C m):(nu_flat_size (-T')<=nu_flat_size T')%E.
  apply: le_ereal_inf_tmp=> _ [A [S [hD ->]]].
  apply: le_trans (nu_flat_size_lower (nu_flat_decomposition_opp hD)) _.
  by rewrite !current_mass_negate.
by apply/eqP; rewrite eq_le h /=; have:=h (-T); rewrite opprK.
Qed.

(** Source for [nu_flat_size_multiple]: Federer 4.2.26, p. 424, every
    member of nu F_(m,K)(U) has F^nu_K zero (R = 0, S = 0).  Supporting
    lemma. *)
Lemma nu_flat_size_multiple m (Q:C m):IF m Q->nu_flat_size (Q*+nu)=0.
Proof.
move=> hQ; apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
have hD:nu_flat_decomposition (Q*+nu) 0 0.
  split; first exact: rectifiable_current_zero.
  split; first exact: rectifiable_current_zero.
  by exists Q; split=> //; rewrite raddf0 !add0r.
by apply: le_trans (nu_flat_size_lower hD) _; rewrite !current_mass_zero adde0.
Qed.

(** Source for [nu_flat_size_zero]: Federer 4.2.26, p. 424,
    F^nu_K(0) = 0.  Supporting lemma. *)
Lemma nu_flat_size_zero m:nu_flat_size (0:C m)=0.
Proof.
rewrite -(mul0rn _ nu); apply: nu_flat_size_multiple.
exact: integral_flat_current_zero_supported.
Qed.

(** Source for [federer_4_2_26_null_subgroup]: Federer 4.2.26, p. 424,
    "F_(m,K)(U) cap {T: F^nu_K(T) = 0} is an additive subgroup of
    F_(m,K)(U)".  Direct formalisation. *)
Theorem federer_4_2_26_null_subgroup m:
  is_subgroup (fun T S:C m=>T+S) (fun T=>-T) 0
    (fun T=>IF m T/\nu_flat_size T=0).
Proof.
have hIF:=@integral_flat_current_subgroup_supported R h2 n U hU K m.
constructor.
- by split; [exact: subgroup_unit hIF|exact: nu_flat_size_zero].
- move=> T S [hT eT] [hS eS]; split; first exact: subgroup_mul hIF _ _ hT hS.
  apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
  by have:=federer_4_2_26_flat_size_subadditive hT hS; rewrite eT eS adde0.
- move=> T [hT eT]; split; first exact: subgroup_inv hIF _ hT.
  by rewrite nu_flat_size_opp.
Qed.

(** Source for [federer_4_2_26_null_closure]: Federer 4.2.26, p. 424,
    F_(m,K)(U) cap {T: F^nu_K(T) = 0} "equals the F_K closure of nu
    F_(m,K)(U)".  Direct formalisation: T lies in the null subgroup if
    and only if T in F_(m,K)(U) and for every epsilon > 0 some Q in
    F_(m,K)(U) has F_K(T - nu Q) < epsilon. *)
Theorem federer_4_2_26_null_closure m (T:C m):
  IF m T/\nu_flat_size T=0<->
  IF m T/\forall e:R,0<e->exists Q:C m,exists a:R,IF m Q/\
    @is_integral_flat_size R h2 n m U hU K (T-Q*+nu) a/\a<e.
Proof.
split=> -[hT h]; split=> //.
  move=> e he; have[A [S [[hA [hS [Q [hQ eT]]]] hc]]]:=
    nu_flat_size_approximate hT he.
  have hD:IF m (T-Q*+nu).
    by exists A, S; split=> //; split=> //; rewrite eT addrK.
  exists Q, (Size m _ hD); split=> //; split.
    exact: IntegralFlatSize.laws.
  rewrite -lte_fin; rewrite h add0e in hc; apply: (le_lt_trans _ hc).
  apply: (integral_flat_size_lower (IntegralFlatSize.laws R h2 n m U hU K _ hD))
    hA hS _.
  by rewrite eT addrK.
apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
apply/lee_addgt0Pr=> e he; rewrite add0e.
have[Q [a [hQ [ha hae]]]]:=h e he.
have hQn:=nu_flat_integral_flat_natmul nu hQ.
have hD:IF m (T-Q*+nu).
  exact: integral_flat_current_subtract_supported.
have:=federer_4_2_26_flat_size_subadditive hD hQn.
rewrite subrK nu_flat_size_multiple // adde0=> hle.
apply: le_trans hle _; apply: le_trans (nu_flat_size_le_integral_flat hD) _.
rewrite lee_fin (integral_flat_size_unique
  (IntegralFlatSize.laws R h2 n m U hU K _ hD) ha); exact: ltW.
Qed.

(** Source for [federer_4_2_26_integral_choice]: Federer 4.2.26, p. 423,
    "Since I_(m,K)(U) is F_K dense in F_(m,K)(U) one may require that Q
    in I_(m,K)(U)".  Direct formalisation: the infimum is approached by
    admissible triples with Q in I_(m,K)(U). *)
Theorem federer_4_2_26_integral_choice m (T:C m) (hT:IF m T) (e:R):0<e->
  exists A:C m,exists S:C m.+1,exists Q:C m,
    Rect m A/\Rect m.+1 S/\Int m Q/\T=A+bd m S+Q*+nu/\
    (M m A+M m.+1 S<nu_flat_size T+e%:E)%E.
Proof.
move=> he.
have he2:0<e/2 by rewrite divr_gt0.
have[A [S [[hA [hS [Q [hQ eT]]]] hc]]]:=nu_flat_size_approximate hT he2.
pose eta:=e/4/(nu%:R+1).
have hnu:0<nu%:R+1:>R by rewrite ltr_wpDl.
have heta:0<eta by rewrite /eta !divr_gt0.
have[P [hP [hD hsz]]]:=integral_current_dense_integral_flat_size hQ heta.
have[A' [S' [hA' [hS' [eQ hc']]]]]:=integral_flat_size_approximate
  (IntegralFlatSize.laws R h2 n m U hU K (Q-P) hD) heta.
exists (A+A'*+nu), (S+S'*+nu), P; split.
  by apply: rectifiable_current_add=> //; exact: nu_flat_rect_natmul.
split; first by apply: rectifiable_current_add=> //; exact: nu_flat_rect_natmul.
split=> //; split.
  rewrite eT raddfD raddfMn -[Q](subrK P) eQ mulrnDl mulrnDl.
  by rewrite -!addrA; congr (_+_); rewrite !addrA (addrC _ (bd m S)) -!addrA
    (addrCA (A'*+nu)).
have hfin:=nu_flat_size_fin_num hT.
have hmA':=current_mass_nonnegative A'.
have hmS':=current_mass_nonnegative S'.
have hA'f:M m A'\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (leeDl _ hmS') _.
  exact: lt_le_trans hc' (leey _).
have hS'f:M m.+1 S'\is a fin_num.
  rewrite ge0_fin_numE //; apply: le_lt_trans (leeDr _ hmA') _.
  exact: lt_le_trans hc' (leey _).
have hAf:M m A\is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  apply: le_lt_trans (leeDl _ (current_mass_nonnegative S)) _.
  apply: lt_le_trans hc _; rewrite -(fineK hfin) -EFinD; exact: leey.
have hSf:M m.+1 S\is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  apply: le_lt_trans (leeDr _ (current_mass_nonnegative A)) _.
  apply: lt_le_trans hc _; rewrite -(fineK hfin) -EFinD; exact: leey.
apply: le_lt_trans (leeD (current_mass_subadditive _ _)
  (current_mass_subadditive _ _)) _.
apply: le_lt_trans (leeD (leeD2l _ (nu_flat_mass_natmul A' nu))
  (leeD2l _ (nu_flat_mass_natmul S' nu))) _.
move: hc hc'; rewrite -(fineK hfin) -(fineK hA'f) -(fineK hS'f)
  -(fineK hAf) -(fineK hSf) -!EFinM -!EFinD !lte_fin=> hc hc'.
have hnu':nu%:R*fine (M m A')+nu%:R*fine (M m.+1 S')<=
  (fine (M m A')+fine (M m.+1 S'))*(nu%:R+1).
  rewrite -mulrDr mulrC; apply: ler_wpM2l; last by rewrite lerDl.
  by rewrite addr_ge0 // fine_ge0 // current_mass_nonnegative.
have hc2:(fine (M m A')+fine (M m.+1 S'))*(nu%:R+1)<=2*eta*(nu%:R+1).
  rewrite ler_pM2r //; apply: ltW; apply: lt_le_trans hc' _; lra.
have hnz:nu%:R+1!=0:>R by rewrite lt0r_neq0.
have hfinal:2*eta*(nu%:R+1)=e/2 by rewrite -mulrA /eta divfK //; lra.
lra.
Qed.

(** Source for [nu_flat_integral_rect]: Federer 4.1.24, p. 381,
    I_(m,K)(U) is contained in R_(m,K)(U); used in 4.2.26, p. 423.
    Supporting lemma. *)
Lemma nu_flat_integral_rect d (T:C d):Int d T->Rect d T.
Proof. by case: d T=> [|j] T //; case. Qed.

(** Source for [federer_4_2_26_integral_terms]: Federer 4.2.26, p. 423,
    "in case T in I_(m,K)(U) such a choice of Q implies R in I_(m,K)(U)
    and S in I_(m+1,K)(U)".  Direct formalisation. *)
Theorem federer_4_2_26_integral_terms m (T A Q:C m) (S:C m.+1):
  Int m T->Rect m A->Rect m.+1 S->Int m Q->T=A+bd m S+Q*+nu->
  Int m A/\Int m.+1 S.
Proof.
move=> hT hA hS hQ eT.
have hG d:=@rectifiable_current_subgroup R h2 n d U hU K.
have hRS:Rect m (bd m S).
  have->:bd m S=T-A-Q*+nu by rewrite eT addrAC addrK addrC addKr.
  apply: (subgroup_mul (hG m)).
    apply: (subgroup_mul (hG m)); first exact: nu_flat_integral_rect.
    exact: rectifiable_current_negate.
  apply: rectifiable_current_negate; apply: nu_flat_rect_natmul.
  exact: nu_flat_integral_rect.
split; last by split.
suff hgen:forall d (T' A' Q':C d) (S':C d.+1),Int d T'->Int d Q'->
    Rect d A'->T'=A'+bd d S'+Q'*+nu->Int d A'.
  exact: (hgen m T A Q S hT hQ hA eT).
case=> [|j] T' A' Q' S' hT' hQ' hA' eT' //.
split=> //; have->:bd j A'=bd j T'-bd j Q'*+nu.
  by rewrite eT' !raddfD raddfMn /= current_boundary_squared addr0 addrK.
apply: (subgroup_mul (hG j)); first by case: hT'.
by apply: rectifiable_current_negate; apply: nu_flat_rect_natmul; case: hQ'.
Qed.

End NuFlatSize.
