(** Federer (1969), 4.2.26, pp. 426-427: the mass modulo nu.
    "Whenever T in F_m(U) we define M^nu(T) as the least t in R-bar such
    that for every epsilon > 0 there exists a compact subset K of U and
    a rectifiable current R in R_(m,K)(U) with F^nu_K(T - R) <= epsilon
    and M(R) <= t + epsilon" (p. 426), and "Clearly M^nu(T_1 + T_2) <=
    M^nu(T_1) + M^nu(T_2) for T_1, T_2 in F_m(U), M^nu(T_1) = M^nu(T_2)
    if T_1 = T_2 mod nu, ... and M^nu is lowersemicontinuous on
    F_(m,K)(U) relative to F^nu_K" (p. 427).  The file defines M^nu as
    an infimum in the extended reals, proves that the infimum is
    attained (it is the least such t), and proves subadditivity,
    invariance under congruence and lower semicontinuity.  The
    inequality F^nu_K(T) <= M^nu(T) for spt T c Int K needs the
    approximating sequences of p. 426 and is proved in
    FlatChainsModNuMassApprox.v. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic CurrentVariationSubadditive RectifiableCurrentApproximationUP
  RectifiableCurrentAlgebra IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentMonotone IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralCurrentFlatDensity FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuRepresentative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').

(** Source for [nu_mass_condition]: Federer 4.2.26, p. 426, the
    condition on t in the definition of M^nu(T): "for every epsilon > 0
    there exists a compact subset K of U and a rectifiable current R in
    R_(m,K)(U) with F^nu_K(T - R) <= epsilon and M(R) <= t + epsilon".
    Definition. *)
Definition nu_mass_condition m (T:C m) (t : \bar R):Prop:=
  forall e:R,0<e->exists (E:Index) (Q:C m),RectIn E m Q/\
    (Fnu E m (T-Q)<=e%:E)%E/\(M m Q<=t+e%:E)%E.

(** Source for [nu_mass]: Federer 4.2.26, p. 426, "M^nu(T) as the least
    t in R-bar such that" [nu_mass_condition] holds.  Definition, as the
    infimum in the extended reals of the set of such t; that the
    infimum satisfies the condition is [federer_4_2_26_mass_least]. *)
Definition nu_mass m (T:C m) : \bar R :=
  ereal_inf [set t|nu_mass_condition T t].

(** Source for [nu_mass_condition_ge0]: Federer 4.2.26, p. 426, every t
    satisfying the condition defining M^nu(T) is nonnegative, since
    0 <= M(R) <= t + epsilon.  Supporting lemma. *)
Lemma nu_mass_condition_ge0 m (T:C m) t:nu_mass_condition T t->(0<=t)%E.
Proof.
move=> ht; apply/lee_addgt0Pr=> e he.
have [E [Q [_ [_ hQ]]]]:=ht e he.
exact: le_trans (current_mass_nonnegative Q) hQ.
Qed.

(** Source for [nu_mass_ge0]: Federer 4.2.26, p. 426, M^nu(T) >= 0.
    Supporting lemma. *)
Lemma nu_mass_ge0 m (T:C m):(0<=nu_mass T)%E.
Proof. by apply: le_ereal_inf_tmp=> t; exact: nu_mass_condition_ge0. Qed.

(** Source for [nu_mass_le]: Federer 4.2.26, p. 426, M^nu(T) is at most
    every t satisfying the defining condition.  Supporting lemma. *)
Lemma nu_mass_le m (T:C m) t:nu_mass_condition T t->(nu_mass T<=t)%E.
Proof. by move=> ht; exact: ereal_inf_lbound. Qed.

(** Source for [nu_mass_condition_pinfty]: Federer 4.2.26, p. 426, for T
    in F_m(U) the value t = oo satisfies the defining condition of
    M^nu(T), because I_(m,K)(U) is F_K dense in F_(m,K)(U) (4.1.24,
    p. 382) and F^nu_K <= F_K.  Supporting lemma: the set of admissible
    t is not empty. *)
Lemma nu_mass_condition_pinfty m (T:C m):
  GIF m T->nu_mass_condition T +oo%E.
Proof.
move=> [K hK] e he.
have [P [hP [hD hS]]]:=@integral_current_dense_integral_flat_size R h2 n m U
  hU K T hK e he.
exists K, P; split; first exact: integral_current_is_rectifiable_supported hP.
split; last by rewrite addye ?leey.
apply: le_trans (@nu_flat_size_le_integral_flat R h2 n U hU K nu m (T-P)
  hD) _.
by rewrite lee_fin ltW.
Qed.

(** Source for [federer_4_2_26_mass_least]: Federer 4.2.26, p. 426,
    "M^nu(T) as the least t in R-bar such that for every epsilon > 0
    there exists a compact subset K of U and a rectifiable current
    R in R_(m,K)(U) with F^nu_K(T - R) <= epsilon and M(R) <= t +
    epsilon", for T in F_m(U).  Direct formalisation: the infimum
    [nu_mass] satisfies the condition and is below every t
    satisfying it. *)
Theorem federer_4_2_26_mass_least m (T:C m):
  GIF m T->nu_mass_condition T (nu_mass T)/\
    forall t,nu_mass_condition T t->(nu_mass T<=t)%E.
Proof.
move=> hT; split; last by move=> t; exact: nu_mass_le.
have [hinf|hfin]:=eqVneq (nu_mass T) +oo%E.
  by rewrite hinf; exact: nu_mass_condition_pinfty.
have hN:nu_mass T\is a fin_num.
  by rewrite ge0_fin_numE ?nu_mass_ge0 // ltey.
move=> e he.
have he2:0<e/2 by rewrite divr_gt0.
have [t ht hlt]:=lb_ereal_inf_adherent he2 hN.
have [E [Q [hQ [hF hM]]]]:=ht (e/2) he2.
exists E, Q; split=> //; split.
  by apply: le_trans hF _; rewrite lee_fin; lra.
apply: le_trans hM _.
have hlt':(t<(fine (nu_mass T)+e/2)%:E)%E by rewrite EFinD fineK.
have ht0:=nu_mass_condition_ge0 ht.
have htN:t\is a fin_num.
  by rewrite ge0_fin_numE // (lt_trans hlt') // ltry.
rewrite -(fineK htN) -(fineK hN) -!EFinD lee_fin.
by rewrite -(fineK htN) lte_fin in hlt'; lra.
Qed.

(** Source for [nu_flat_size_add_any]: Federer 4.2.26, p. 423, the
    subadditivity of F^nu_K, extended to all currents (both sides are oo
    off F_(m,K)(U)).  Supporting lemma. *)
Lemma nu_flat_size_add_any (E:Index) m (A B:C m):
  (Fnu E m (A+B)<=Fnu E m A+Fnu E m B)%E.
Proof.
have hA0:=@nu_flat_size_nonnegative R h2 n U hU E nu m A.
have hB0:=@nu_flat_size_nonnegative R h2 n U hU E nu m B.
have [hA|hA]:=eqVneq (Fnu E m A) +oo%E.
  by rewrite hA addye ?leey // gt_eqF // (lt_le_trans ltNy0 hB0).
have [hB|hB]:=eqVneq (Fnu E m B) +oo%E.
  by rewrite hB addey ?leey // gt_eqF // (lt_le_trans ltNy0 hA0).
apply: federer_4_2_26_flat_size_subadditive.
  apply: (@nu_flat_size_finite_integral_flat R h2 n U hU nu E m).
  by rewrite ltey.
apply: (@nu_flat_size_finite_integral_flat R h2 n U hU nu E m).
by rewrite ltey.
Qed.

(** Source for [nu_flat_size_union_left]: Federer 4.2.26, p. 425,
    F^nu_K decreases as K increases (here K c K u K').  Supporting
    lemma. *)
Lemma nu_flat_size_union_left (E E':Index) m (T:C m):
  (Fnu (Un E E') m T<=Fnu E m T)%E.
Proof. by apply: nu_flat_size_mono=> x hx; left. Qed.

(** Source for [nu_flat_size_union_right]: Federer 4.2.26, p. 425,
    F^nu_K decreases as K increases (here K' c K u K').  Supporting
    lemma. *)
Lemma nu_flat_size_union_right (E E':Index) m (T:C m):
  (Fnu (Un E E') m T<=Fnu E' m T)%E.
Proof. by apply: nu_flat_size_mono=> x hx; right. Qed.

(** Source for [nu_flat_size_triangle_union]: Federer 4.2.26, pp.
    423-425: F^nu_(K u K')(A + B) <= F^nu_K(A) + F^nu_K'(B), from
    subadditivity and monotonicity in K.  Supporting lemma. *)
Lemma nu_flat_size_triangle_union (E E':Index) m (A B:C m):
  (Fnu (Un E E') m (A+B)<=Fnu E m A+Fnu E' m B)%E.
Proof.
apply: le_trans (nu_flat_size_add_any _ A B) _.
exact: leeD (nu_flat_size_union_left _ _ _) (nu_flat_size_union_right _ _ _).
Qed.

(** Source for [federer_4_2_26_mass_subadditive]: Federer 4.2.26, p. 427,
    "Clearly M^nu(T_1 + T_2) <= M^nu(T_1) + M^nu(T_2) for T_1, T_2 in
    F_m(U)".  Direct formalisation: R = R_1 + R_2 in R_(m,K_1 u K_2)(U)
    for the currents R_j given by [federer_4_2_26_mass_least]. *)
Theorem federer_4_2_26_mass_subadditive m (T1 T2:C m):
  GIF m T1->GIF m T2->(nu_mass (T1+T2)<=nu_mass T1+nu_mass T2)%E.
Proof.
move=> h1 h2'.
have h10:=nu_mass_ge0 T1; have h20:=nu_mass_ge0 T2.
have [i1|i1]:=eqVneq (nu_mass T1) +oo%E.
  by rewrite i1 addye ?leey // gt_eqF // (lt_le_trans ltNy0 h20).
have [i2|i2]:=eqVneq (nu_mass T2) +oo%E.
  by rewrite i2 addey ?leey // gt_eqF // (lt_le_trans ltNy0 h10).
have f1:nu_mass T1\is a fin_num by rewrite ge0_fin_numE // ltey.
have f2:nu_mass T2\is a fin_num by rewrite ge0_fin_numE // ltey.
apply: nu_mass_le=> e he.
have he2:0<e/2 by rewrite divr_gt0.
have [E1 [Q1 [hQ1 [hF1 hM1]]]]:=(federer_4_2_26_mass_least h1).1 _ he2.
have [E2 [Q2 [hQ2 [hF2 hM2]]]]:=(federer_4_2_26_mass_least h2').1 _ he2.
exists (Un E1 E2), (Q1+Q2); split.
  apply: rectifiable_current_add.
    by apply: (rectifiable_current_compact_monotone (K:=E1))=> // x hx; left.
  by apply: (rectifiable_current_compact_monotone (K:=E2))=> // x hx; right.
split.
  have ->:T1+T2-(Q1+Q2)=(T1-Q1)+(T2-Q2) by rewrite opprD addrACA.
  apply: le_trans (nu_flat_size_triangle_union _ _ _ _) _.
  by apply: le_trans (leeD hF1 hF2) _; rewrite -EFinD lee_fin; lra.
apply: le_trans (current_mass_subadditive Q1 Q2) _.
apply: le_trans (leeD hM1 hM2) _.
rewrite -(fineK f1) -(fineK f2) -!EFinD lee_fin; lra.
Qed.

(** Source for [nu_mass_condition_congruent]: Federer 4.2.26, p. 427,
    "M^nu(T_1) = M^nu(T_2) if T_1 = T_2 mod nu": a t admissible for T_1
    is admissible for T_2, with the compact set K u K_0, where
    F^nu_K0(T_1 - T_2) = 0.  Supporting lemma. *)
Lemma nu_mass_condition_congruent m (T1 T2:C m) t:
  Cong m T1 T2->nu_mass_condition T1 t->nu_mass_condition T2 t.
Proof.
move=> [E0 hE0] ht e he.
have [E [Q [hQ [hF hM]]]]:=ht e he.
exists (Un E0 E), Q; split.
  by apply: (rectifiable_current_compact_monotone (K:=E))=> // x hx; right.
split=> //.
have ->:T2-Q=-(T1-T2)+(T1-Q) by rewrite opprB addrA subrK.
apply: le_trans (nu_flat_size_triangle_union _ _ _ _) _.
by rewrite nu_flat_size_opp hE0 add0e.
Qed.

(** Source for [federer_4_2_26_mass_congruence]: Federer 4.2.26, p. 427,
    "M^nu(T_1) = M^nu(T_2) if T_1 = T_2 mod nu".  Direct formalisation:
    both infima are taken over the same set. *)
Theorem federer_4_2_26_mass_congruence m (T1 T2:C m):
  Cong m T1 T2->nu_mass T1=nu_mass T2.
Proof.
move=> h; rewrite /nu_mass; congr ereal_inf.
apply/seteqP; split=> t /=; first exact: nu_mass_condition_congruent.
exact: nu_mass_condition_congruent (nu_congruent_sym h).
Qed.

(** Source for [federer_4_2_26_mass_lower_semicontinuous]: Federer
    4.2.26, p. 427, "M^nu is lowersemicontinuous on F_(m,K)(U) relative
    to F^nu_K".  Direct formalisation at each T in F_(m,K)(U): every
    t < M^nu(T) has eta > 0 with t < M^nu(T') whenever T' in
    F_(m,K)(U) and F^nu_K(T' - T) < eta.  Proof: otherwise t satisfies
    the condition defining M^nu(T). *)
Theorem federer_4_2_26_mass_lower_semicontinuous (K:Index) m (T:C m) t:
  IFIn K m T->(t<nu_mass T)%E->
  exists eta:R,0<eta/\forall T':C m,IFIn K m T'->
    (Fnu K m (T'-T)<eta%:E)%E->(t<nu_mass T')%E.
Proof.
move=> hT ht.
have [ht0|ht0]:=ltP t 0%E.
  exists 1; split=> // T' _ _.
  exact: lt_le_trans ht0 (nu_mass_ge0 T').
have htN:t\is a fin_num.
  by rewrite ge0_fin_numE // (lt_le_trans ht) ?leey.
apply: contrapT=> hno.
suff:(nu_mass T<=t)%E by rewrite leNgt ht.
apply: nu_mass_le=> e he.
have he2:0<e/2 by rewrite divr_gt0.
have [T' [hT' [hF' hM']]]:exists T':C m,IFIn K m T'/\
    (Fnu K m (T'-T)<(e/2)%:E)%E/\(nu_mass T'<=t)%E.
  apply: contrapT=> hall; apply: hno; exists (e/2); split=> // T' h1 h3.
  rewrite ltNge; apply/negP=> h4; apply: hall; exists T'.
  by split.
have hG:GIF m T' by exists K.
have [E [Q [hQ [hF hM]]]]:=(federer_4_2_26_mass_least hG).1 _ he2.
exists (Un K E), Q; split.
  by apply: (rectifiable_current_compact_monotone (K:=E))=> // x hx; right.
split.
  have ->:T-Q=-(T'-T)+(T'-Q) by rewrite opprB addrA subrK.
  apply: le_trans (nu_flat_size_triangle_union _ _ _ _) _.
  rewrite nu_flat_size_opp.
  apply: le_trans (leeD (ltW hF') hF) _.
  by rewrite -EFinD lee_fin; lra.
apply: le_trans hM _.
have hN':=nu_mass_ge0 T'.
have hfin':nu_mass T'\is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hM') // -(fineK htN) ltry.
rewrite -(fineK htN) -(fineK hfin') in hM' *.
by rewrite -!EFinD lee_fin; rewrite lee_fin in hM'; lra.
Qed.

End NuMass.
