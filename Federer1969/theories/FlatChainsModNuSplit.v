(** Federer (1969), 4.2.26, p. 428: "Assuming A c U, T in F_m(U) and
    M^nu(T) < oo, we say that A splits T modulo nu if and only if there
    exists X in F_m(U) with M^nu(X) < oo and ||T||^nu = ||X||^nu + ||T -
    X||^nu, ||X||^nu(U ~ A) = 0 = ||T - X||^nu(A)"; such X are congruent
    modulo nu, and their class is (T)^nu restricted A.  The measure
    ||Y||^nu of any Y in F_m(U) with M^nu(Y) < oo is [nu_variation]
    (the measure of any approximating sequence, 2.5.14).  Endpoints:
    [federer_4_2_26_split_unique], [federer_4_2_26_split_congruence],
    [federer_4_2_26_split_part]. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet SmoothCompactNeighbourhoods
  FiniteCoordinates CurrentDomain CurrentDomainGeometry SubtypeCompactHausdorff
  IsotropyGroupTopology CurrentSpaces CurrentSupportGeometry
  CurrentSupportNegate CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuInterior FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuBoundaryApprox
  FlatChainsModNuWeakVariation FlatChainsModNuVariationMeasure
  FlatChainsModNuVariationProfileSum FlatChainsModNuVariationSubadditive
  FlatChainsModNuVariationNegate.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSplit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation Cong p T S:=(@nu_congruent R h2 n U hU nu p T S).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').

(** Source for [nu_variation]: Federer 4.2.26, p. 427, "a Daniell
    integral ||T||^nu, which is necessarily the same for all such
    approximating sequences", regarded as a measure (2.5.14).
    Definition: ||Y||^nu is the measure of an approximating sequence of
    Y, chosen when one exists (0 otherwise); [nu_variationE] shows that
    every approximating sequence gives it. *)
Definition nu_variation m (Y:C m):set UT->\bar R:=
  xget (fun=>0%E) [set phi:set UT->\bar R|exists (K:Index) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)),
    (forall x,spt m Y x->Int (smooth_compact_carrier K) x)/\
    nu_approximating_sequence nu K Y Rs/\phi=nu_weak_variation_measure hRr].

(** Source for [nu_variation_data]: Federer 4.2.26, p. 426, "there
    exists a sequence of currents R_i in I_(m,K)(U) such that ...";
    supporting lemma: every Y in F_m(U) has a compact K with spt Y c
    Int K (4.1.14 neighbourhoods) and an approximating sequence relative
    to K ([federer_4_2_26_mass_approximating_sequence]). *)
Lemma nu_variation_data m (Y:C m):
  GIF m Y->exists (K:Index) (Rs:nat->C m) (hRr:forall i,reprC m (Rs i)),
    (forall x,spt m Y x->Int (smooth_compact_carrier K) x)/\
    nu_approximating_sequence nu K Y Rs.
Proof.
move=>hY; have [E hE]:=hY.
have [K hK]:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU E.
have hYK x:spt m Y x->Int (smooth_compact_carrier K) x.
  by move=>hx; apply: hK; exact: (nu_flat_support_in hE) x hx.
have [Rs [hI [hB [hF [hM hm]]]]]:=
  federer_4_2_26_mass_approximating_sequence nu hY hYK.
have hRr i:reprC m (Rs i):=(integral_current_normal_supported (hI i)).1.1.1.
exists K, Rs, hRr; split=>//; split=>//; split; first by exists 3.
by split.
Qed.

(** Source for [nu_variationE]: Federer 4.2.26, p. 427, "which is
    necessarily the same for all such approximating sequences";
    supporting lemma: ||Y||^nu is the measure of every approximating
    sequence ([federer_4_2_26_variation_measure_unique]). *)
Lemma nu_variationE (K:Index) m (Y:C m) (Rs:nat->C m)
    (hRr:forall i,reprC m (Rs i)):
  GIF m Y->(Mnu m Y< +oo)%E->
  (forall x,spt m Y x->Int (smooth_compact_carrier K) x)->
  nu_approximating_sequence nu K Y Rs->
  nu_variation Y=nu_weak_variation_measure hRr.
Proof.
move=>hY hMY hYK happ; rewrite /nu_variation.
set P:=[set phi:set UT->\bar R|_].
have hex:exists phi,P phi by exists (nu_weak_variation_measure hRr), K, Rs, hRr.
have [K' [Rs' [hRr' [hK' [happ' ->]]]]]:=xgetPex (fun=>0%E) hex.
apply: (federer_4_2_26_variation_measure_unique hRr' hRr hY hY hK' hYK _ hMY
  happ' happ).
by exists K; rewrite subrr nu_flat_size_zero.
Qed.

(** Source for [nu_variation_total]: Federer 4.2.26, p. 427,
    "||T||^nu(U) = M^nu(T)"; supporting lemma for [nu_variation]. *)
Lemma nu_variation_total m (Y:C m):
  GIF m Y->(Mnu m Y< +oo)%E->
  is_measure (nu_variation Y)/\is_radon_measure (nu_variation Y)/\
  nu_variation Y [set:UT]=Mnu m Y.
Proof.
move=>hY hMY; have [K [Rs [hRr [hYK happ]]]]:=nu_variation_data hY.
rewrite (nu_variationE hRr hY hMY hYK happ).
by have [hm [hr [_ ht]]]:=
  federer_4_2_26_variation_measure_total hRr hY hYK happ hMY.
Qed.

(** Source for [nu_variation_congruence]: Federer 4.2.26, p. 427,
    "depends only on the congruence class of T modulo nu"; supporting
    lemma for [nu_variation]. *)
Lemma nu_variation_congruence m (Y Y':C m):
  GIF m Y->GIF m Y'->(Mnu m Y< +oo)%E->Cong m Y Y'->
  nu_variation Y=nu_variation Y'.
Proof.
move=>hY hY' hMY hC.
have hMY':(Mnu m Y'< +oo)%E by rewrite -(federer_4_2_26_mass_congruence hC).
have [K [Rs [hRr [hYK happ]]]]:=nu_variation_data hY.
have [K' [Rs' [hRr' [hYK' happ']]]]:=nu_variation_data hY'.
rewrite (nu_variationE hRr hY hMY hYK happ)
  (nu_variationE hRr' hY' hMY' hYK' happ').
exact: (federer_4_2_26_variation_measure_unique hRr hRr' hY hY' hYK hYK' hC
  hMY happ happ').
Qed.

(** Source for [nu_gif_sub]: Federer 4.2.26, p. 428, "X in F_m(U)",
    "T - X"; supporting lemma: F_m(U) is a group (4.1.24). *)
Lemma nu_gif_sub m (Y1 Y2:C m):GIF m Y1->GIF m Y2->GIF m (Y1-Y2).
Proof.
move=>[E1 h1] [E2 h2']; exists (Un E1 E2).
apply: integral_flat_current_subtract_supported.
  by apply: (integral_flat_current_compact_monotone _ h1)=> x hx; left.
by apply: (integral_flat_current_compact_monotone _ h2')=> x hx; right.
Qed.

(** Source for [nu_mass_sub_finite]: Federer 4.2.26, p. 428, "M^nu(X)
    < oo"; supporting lemma: M^nu(Y_1 - Y_2) <= M^nu(Y_1) + M^nu(Y_2)
    < oo (p. 427, subadditivity, and M^nu(-Y) = M^nu(Y)). *)
Lemma nu_mass_sub_finite m (Y1 Y2:C m):
  GIF m Y1->GIF m Y2->(Mnu m Y1< +oo)%E->(Mnu m Y2< +oo)%E->
  (Mnu m (Y1-Y2)< +oo)%E.
Proof.
move=>h1 h2' hM1 hM2.
have hN:GIF m (-Y2) by have:=nu_gif_sub (nu_gif_sub h2' h2') h2';
  rewrite subrr sub0r.
apply: le_lt_trans
  (@federer_4_2_26_mass_subadditive R h2 n U hU nu m _ _ h1 hN) _.
by rewrite nu_mass_negate lte_add_pinfty.
Qed.

(** Source for [nu_variation_negate]: Federer 4.2.26, p. 428, used in
    "||X - X'||^nu <= [||X||^nu + ||X'||^nu]"; supporting lemma:
    ||-Y||^nu = ||Y||^nu. *)
Lemma nu_variation_negate m (Y:C m):
  GIF m Y->(Mnu m Y< +oo)%E->nu_variation (-Y)=nu_variation Y.
Proof.
move=>hY hMY; have [K [Rs [hRr [hYK happ]]]]:=nu_variation_data hY.
have hN i:reprC m (-Rs i).
  exact: (integral_current_normal_supported
    (integral_current_negate_supported (happ.1 i))).1.1.1.
have hY':GIF m (-Y) by have:=nu_gif_sub (nu_gif_sub hY hY) hY;
  rewrite subrr sub0r.
have hMN:(Mnu m (-Y)< +oo)%E by rewrite nu_mass_negate.
have hYK' x:spt m (-Y) x->Int (smooth_compact_carrier K) x.
  by rewrite current_support_negate; exact: hYK.
rewrite (nu_variationE hN hY' hMN hYK' (nu_approximating_negate happ))
  (nu_variationE hRr hY hMY hYK happ).
exact: (nu_weak_variation_measure_negate hRr hN).2.
Qed.

(** Source for [nu_variation_subadditive]: Federer 4.2.26, p. 428,
    "||T_1 + T_2||^nu <= ||T_1||^nu + ||T_2||^nu"; the endpoint
    [federer_4_2_26_variation_measure_subadditive] for [nu_variation]. *)
Lemma nu_variation_subadditive m (Y1 Y2:C m):
  GIF m Y1->GIF m Y2->(Mnu m Y1< +oo)%E->(Mnu m Y2< +oo)%E->
  forall B,(nu_variation (Y1+Y2) B<=nu_variation Y1 B+nu_variation Y2 B)%E.
Proof.
move=>h1 h2' hM1 hM2 B.
have [K1 [R1 [hr1 [hK1 happ1]]]]:=nu_variation_data h1.
have [K2 [R2 [hr2 [hK2 happ2]]]]:=nu_variation_data h2'.
have [h3 [_ hM3]]:=nu_sum_integral_flat h1 h2' hK1 hK2 hM1 hM2.
have [K3 [R3 [hr3 [hK3 happ3]]]]:=nu_variation_data h3.
rewrite (nu_variationE hr1 h1 hM1 hK1 happ1)
  (nu_variationE hr2 h2' hM2 hK2 happ2) (nu_variationE hr3 h3 hM3 hK3 happ3).
exact: (federer_4_2_26_variation_measure_subadditive hr1 hr2 hr3 h1 h2' hK1
  hK2 hK3 hM1 hM2 happ1 happ2 happ3).
Qed.

(** Source for [nu_split_witness]: Federer 4.2.26, p. 428, "there exists
    X in F_m(U) with M^nu(X) < oo and ||T||^nu = ||X||^nu + ||T -
    X||^nu, ||X||^nu(U ~ A) = 0 = ||T - X||^nu(A)".  Definition: X
    witnesses that A splits T modulo nu (A is a subset of U, as a subset
    of the subtype UT). *)
Definition nu_split_witness m (A:set UT) (T X0:C m):Prop:=
  GIF m X0/\(Mnu m X0< +oo)%E/\
  (forall B,nu_variation T B=(nu_variation X0 B+nu_variation (T-X0) B)%E)/\
  nu_variation X0 (~` A)=0%E/\nu_variation (T-X0) A=0%E.

(** Source for [nu_splits]: Federer 4.2.26, p. 428, "we say that A
    splits T modulo nu if and only if there exists X ...".
    Definition (the standing assumptions T in F_m(U), M^nu(T) < oo are
    hypotheses of the results). *)
Definition nu_splits m (A:set UT) (T:C m):Prop:=
  exists X0:C m,nu_split_witness A T X0.

(** Source for [federer_4_2_26_split_unique]: Federer 4.2.26, p. 428, "we
    note that if these conditions are satisfied by two currents X and
    X', then ||X - X'||^nu(U ~ A) <= [||X||^nu + ||X'||^nu](U ~ A) = 0,
    ||X - X'||^nu(A) <= [||X - T||^nu + ||T - X'||^nu](A) = 0, hence
    M^nu(X - X') = 0".  Direct formalisation; the conclusion also states
    the congruence X = X' mod nu (F^nu_K(X - X') <= M^nu(X - X') = 0 for
    spt(X - X') c Int K, p. 427). *)
Theorem federer_4_2_26_split_unique m (A:set UT) (T X1 X2:C m):
  GIF m T->(Mnu m T< +oo)%E->
  nu_split_witness A T X1->nu_split_witness A T X2->
  Mnu m (X1-X2)=0%E/\Cong m X1 X2.
Proof.
move=>hT hMT [hG1 [hM1 [_ [h1c h1a]]]] [hG2 [hM2 [_ [h2c h2a]]]].
have hD:=nu_gif_sub hG1 hG2.
have hMD:=nu_mass_sub_finite hG1 hG2 hM1 hM2.
have hTX1:=nu_gif_sub hT hG1; have hTX2:=nu_gif_sub hT hG2.
have hMTX1:=nu_mass_sub_finite hT hG1 hMT hM1.
have hMTX2:=nu_mass_sub_finite hT hG2 hMT hM2.
have hN2:GIF m (-X2) by have:=nu_gif_sub (nu_gif_sub hG2 hG2) hG2;
  rewrite subrr sub0r.
have hMN2:(Mnu m (-X2)< +oo)%E by rewrite nu_mass_negate.
have hN1:GIF m (-(T-X1)) by have:=nu_gif_sub (nu_gif_sub hTX1 hTX1) hTX1;
  rewrite subrr sub0r.
have hMN1:(Mnu m (-(T-X1))< +oo)%E by rewrite nu_mass_negate.
have [hm [_ htot]]:=nu_variation_total hD hMD.
have hc:nu_variation (X1-X2) (~` A)=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  apply: le_trans (nu_variation_subadditive hG1 hN2 hM1 hMN2 _) _.
  by rewrite nu_variation_negate // h1c h2c adde0.
have ha:nu_variation (X1-X2) A=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
  have ->:X1-X2=-(T-X1)+(T-X2) by rewrite opprB addrA subrK.
  apply: le_trans (nu_variation_subadditive hN1 hTX2 hMN1 hMTX2 _) _.
  by rewrite nu_variation_negate // h1a h2a adde0.
have h0:=measure_null_union hm ha hc.
rewrite setUCr htot in h0.
split=>//.
have [K [_ [_ [hK _]]]]:=nu_variation_data hD.
exists K; apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT -h0.
exact: federer_4_2_26_mass_flat_le hD hK.
Qed.

(** Source for [federer_4_2_26_split_congruence]: Federer 4.2.26, p. 428,
    "thus A and the congruence class of T modulo nu determine the
    congruence class of X modulo nu": the splitting conditions depend
    only on the class of T.  Direct formalisation (with
    [federer_4_2_26_split_unique]). *)
Theorem federer_4_2_26_split_congruence m (A:set UT) (T T' X0:C m):
  GIF m T->GIF m T'->(Mnu m T< +oo)%E->Cong m T T'->
  nu_split_witness A T X0->nu_split_witness A T' X0.
Proof.
move=>hT hT' hMT hC [hG [hM [hsum [hc ha]]]].
have hMT':(Mnu m T'< +oo)%E by rewrite -(federer_4_2_26_mass_congruence hC).
have hCX:Cong m (T-X0) (T'-X0).
  by have [E hE]:=hC; exists E; rewrite opprB addrA subrK.
have e1:=nu_variation_congruence hT hT' hMT hC.
have e2:=nu_variation_congruence (nu_gif_sub hT hG) (nu_gif_sub hT' hG)
  (nu_mass_sub_finite hT hG hMT hM) hCX.
split=>//; split=>//; split; first by move=>B; rewrite -e1 -e2.
by rewrite -e2.
Qed.

(** Source for [nu_split_part]: Federer 4.2.26, p. 428, "the congruence
    class of X modulo nu, which we denote (T)^nu restricted A".
    Definition: a representative X of that class, chosen among the
    witnesses (0 when A does not split T). *)
Definition nu_split_part m (A:set UT) (T:C m):C m:=
  xget 0 [set X0|nu_split_witness A T X0].

(** Source for [federer_4_2_26_split_part]: Federer 4.2.26, p. 428, "A
    and the congruence class of T modulo nu determine the congruence
    class of X modulo nu, which we denote (T)^nu restricted A".  Direct
    formalisation: if A splits T, then [nu_split_part] is a witness and
    every witness is congruent to it modulo nu. *)
Theorem federer_4_2_26_split_part m (A:set UT) (T:C m):
  GIF m T->(Mnu m T< +oo)%E->nu_splits A T->
  nu_split_witness A T (nu_split_part A T)/\
  forall X0,nu_split_witness A T X0->Cong m X0 (nu_split_part A T).
Proof.
move=>hT hMT hs.
have hP:=xgetPex 0 hs; split=>// X0 hX0.
by have [_]:=federer_4_2_26_split_unique hT hMT hX0 hP.
Qed.

End NuSplit.
