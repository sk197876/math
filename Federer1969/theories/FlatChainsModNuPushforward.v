(** Federer (1969), 4.2.26, p. 424: "If T in F_(m,K)(U), then
    F^nu_(f(K))(f_# T) <= sup{Lip(f|K)^m, Lip(f|K)^(m+1)} F^nu_K(T) for
    every locally Lipschitzian map f of U into an open subset V of
    another Euclidean space".  A decomposition T = R + boundary S + nu Q
    is carried to f_# T = f_# R + boundary f_# S + nu f_# Q, with the
    mass estimates of 4.1.14 on K and the image classes of 4.1.24.  The
    pushforward is the library flat Lipschitz pushforward of 4.1.14; the
    target dimension is written p and Lip(f|K) is the least Lipschitz
    constant L of f on K. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic FlatCurrentsUP FlatCurrentUnion
  FlatCurrentBoundary CurrentLipschitzCompactImage
  CurrentCompactLipschitzPushforwardUP CurrentCompactLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentNormalLipschitzMassBound
  CurrentLipschitzFlatCoefficient RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentPushforward
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdditiveSubgroupRepresentationUP IntegralCurrentGroupSpaces
  AdditiveSizeMetric FlatChainsModNuFactor FlatChainsModNuSize
  FlatChainsModNuGroup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatPushforward.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R p).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variables (U:set X) (V:set Y).
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hV:forall y,V y->norm_domain_interior NY V y.
Variable f:X->Y.
Hypothesis hImage:forall x,U x->V (f x).
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable K:smooth_compact_set hNX U.
Variable nu:nat.
Local Notation fK:=(@current_lipschitz_compact_image R n p U V hU f hImage
  hLocal K).
Local Notation CU:=(fun d=>@current_space R h2 n U hU d).
Local Notation CV:=(fun d=>@current_space R h2 p V hV d).
Local Notation MU:=(fun d=>@CurrentMass.value R h2 n d U hU).
Local Notation MV:=(fun d=>@CurrentMass.value R h2 p d V hV).
Local Notation bdU:=(fun d=>@current_boundary R h2 n d U hU).
Local Notation bdV:=(fun d=>@current_boundary R h2 p d V hV).
Local Notation Flat:=(fun d=>@is_flat_current R h2 n d U hU).
Local Notation Push:=(fun d=>@CurrentFlatLipschitzPushforward.value R h2 n p
  d U V hU hV f hImage hLocal).
Local Notation RectU:=(fun d=>
  @is_rectifiable_current_supported_in R h2 n d U hU K).
Local Notation RectV:=(fun d=>
  @is_rectifiable_current_supported_in R h2 p d V hV fK).
Local Notation IFU:=(fun d=>
  @is_integral_flat_current_supported_in R h2 n U hU d K).
Local Notation IFV:=(fun d=>
  @is_integral_flat_current_supported_in R h2 p V hV d fK).

(** Source for [nu_flat_push_proof]: Federer 4.1.14, p. 371, the
    pushforward f_# T does not depend on the evidence that T is flat;
    used in 4.2.26, p. 424.  Supporting lemma. *)
Lemma nu_flat_push_proof d (T:CU d) (h h':Flat d T):Push d T h=Push d T h'.
Proof. by rewrite (Prop_irrelevance h h'). Qed.

(** Source for [nu_flat_push_congr]: Federer 4.1.14, p. 371, f_# T
    depends only on T.  Supporting lemma for 4.2.26, p. 424. *)
Lemma nu_flat_push_congr d (T T':CU d) (h:Flat d T) (h':Flat d T'):
  T=T'->Push d T h=Push d T' h'.
Proof. by move=> e; move: h'; rewrite -e=> h'; exact: nu_flat_push_proof. Qed.

(** Source for [nu_flat_push_add]: Federer 4.1.14, p. 371, f_# is
    additive on flat chains; used in 4.2.26, p. 424.  Supporting
    lemma. *)
Lemma nu_flat_push_add d (T S:CU d) (hT:Flat d T) (hS:Flat d S)
    (hTS:Flat d (T+S)):Push d (T+S) hTS=Push d T hT+Push d S hS.
Proof.
have hL:=@current_flat_lipschitz_pushforward_linear R h2 n p d U V hU hV f
  hImage hLocal 1 T S hT hS.
rewrite (nu_flat_push_congr hTS (@flat_current_linear_combination R h2 n d U
  hU 1 T S hT hS)); last by rewrite scale1r.
by rewrite hL scale1r.
Qed.

(** Source for [nu_flat_push_zero]: Federer 4.1.14, p. 371, f_# 0 = 0.
    Supporting lemma for 4.2.26, p. 424. *)
Lemma nu_flat_push_zero d (h:Flat d 0):Push d 0 h=0.
Proof.
have hz:Flat d (0+0) by rewrite addr0.
have:=nu_flat_push_add h h hz.
have->:Push d (0+0) hz=Push d 0 h.
  by move: hz; rewrite addr0=> hz; exact: nu_flat_push_proof.
by rewrite -{1}[Push d 0 h]addr0=> /addrI <-.
Qed.

(** Source for [nu_flat_flat_natmul]: Federer 4.1.12, p. 368, F_m(U) is
    a vector space, hence closed under nu-fold sums.  Supporting lemma
    for 4.2.26, p. 424. *)
Lemma nu_flat_flat_natmul d (Q:CU d) k:Flat d Q->Flat d (Q*+k).
Proof.
move=> hQ; elim: k=> [|k ih].
  have:=@flat_current_linear_combination R h2 n d U hU (-1) Q Q hQ hQ.
  by rewrite scaleN1r addNr mulr0n.
have:=@flat_current_linear_combination R h2 n d U hU 1 Q (Q*+k) hQ ih.
by rewrite scale1r mulrS.
Qed.

(** Source for [nu_flat_push_natmul]: Federer 4.1.14, p. 371, f_#(nu Q)
    = nu f_# Q; used in 4.2.26, p. 424.  Supporting lemma. *)
Lemma nu_flat_push_natmul d (Q:CU d) (hQ:Flat d Q) k (hk:Flat d (Q*+k)):
  Push d (Q*+k) hk=(Push d Q hQ)*+k.
Proof.
elim: k hk=> [|k ih] hk.
  by move: hk; rewrite !mulr0n=> hk; exact: nu_flat_push_zero.
have hk':=nu_flat_flat_natmul k hQ.
move: hk; rewrite !mulrS=> hk.
by rewrite (nu_flat_push_add hQ hk') ih.
Qed.

(** Source for [nu_flat_rect_flat]: Federer 4.1.24, p. 380, R_(m,K)(U)
    is contained in F_(m,K)(U); used in 4.2.26, p. 424.  Supporting
    lemma. *)
Lemma nu_flat_rect_flat d (A:CU d):RectU d A->Flat d A.
Proof.
by move=> hA; exists K; exact: rectifiable_current_flat_supported.
Qed.

(** Source for [nu_flat_if_flat]: Federer 4.1.24, p. 381, F_(m,K)(U) is
    contained in F_m(U); used in 4.2.26, p. 424.  Supporting lemma. *)
Lemma nu_flat_if_flat d (Q:CU d):IFU d Q->Flat d Q.
Proof. by move=> hQ; apply: integral_flat_current_is_flat; exists K. Qed.

(** Source for [nu_flat_push_mass]: Federer 4.1.14, p. 371, M(f_# A) <=
    Lip(f|K)^m M(A) for A in R_(m,K)(U); used in 4.2.26, p. 424.
    Supporting lemma. *)
Lemma nu_flat_push_mass d (A:CU d) (hA:Flat d A) L:RectU d A->
  @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L->
  (MV d (Push d A hA)<=(L^+d)%:E*MU d A)%E.
Proof.
move=> hR hL.
have hAK:=rectifiable_current_flat_supported hR.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 n p d U V hU hV
  f hImage hLocal A hA K hAK).
apply: (@current_flat_lipschitz_image_mass_bound R h2 n p d U V hU hV f
  hImage hLocal K A _ L hAK (rectifiable_current_finite_mass hR) _ hL).
exact: CurrentCompactLipschitzPushforward.laws.
Qed.

(** Source for [nu_flat_push_integral_flat]: Federer 4.1.24, p. 380,
    f_# F_(m,K)(U) is contained in F_(m,f(K))(V); used in 4.2.26,
    p. 424.  Supporting lemma. *)
Lemma nu_flat_push_integral_flat d (Q:CU d) (hQ:Flat d Q):
  IFU d Q->IFV d (Push d Q hQ).
Proof.
move=> [A [S [hA [hS eQ]]]].
have hAf:=nu_flat_rect_flat hA.
have hSf:=nu_flat_rect_flat hS.
have hBf:Flat d (bdU d S).
  by case: hSf=> L hL; exists L; exact: flat_current_boundary_supported.
exists (Push d A hAf), (Push d.+1 S hSf); split.
  exact: rectifiable_current_lipschitz_pushforward.
split; first exact: rectifiable_current_lipschitz_pushforward.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n p d U V hU hV f
  hImage hLocal S hSf hBf).
have hAB:Flat d (A+bdU d S).
  by rewrite -[A](scale1r A); exact: flat_current_linear_combination.
by rewrite (nu_flat_push_congr hQ hAB eQ) (nu_flat_push_add hAf hBf hAB).
Qed.

(** Source for [federer_4_2_26_pushforward_bound]: Federer 4.2.26,
    p. 424, "If T in F_(m,K)(U), then F^nu_(f(K))(f_# T) <=
    sup{Lip(f|K)^m, Lip(f|K)^(m+1)} F^nu_K(T) for every locally
    Lipschitzian map f of U into an open subset V of another Euclidean
    space".  Direct formalisation with L = Lip(f|K). *)
Theorem federer_4_2_26_pushforward_bound m (T:CU m) (hT:Flat m T) L:
  IFU m T->
  @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L->
  (@nu_flat_size R h2 p V hV fK nu m (Push m T hT)<=
    (current_lipschitz_flat_coefficient m L)%:E*
    @nu_flat_size R h2 n U hU K nu m T)%E.
Proof.
move=> hIF hLeast.
have hB:=least_metric_lipschitz_bound hLeast.
have hL0:0<=L:=hB.1.
set c:=current_lipschitz_flat_coefficient m L.
have hc0:0<=c by exact: current_lipschitz_flat_coefficient_nonnegative.
have hcm:L^+m<=c by rewrite /c /current_lipschitz_flat_coefficient le_max lexx.
have hcm1:L^+m.+1<=c.
  by rewrite /c /current_lipschitz_flat_coefficient le_max lexx orbT.
have hfin:=nu_flat_size_fin_num nu hIF.
rewrite -(fineK hfin) -EFinM; apply/lee_addgt0Pr=> e he.
have he':0<e/(c+1) by rewrite divr_gt0 // ltr_wpDl.
have[A [S [[hA [hS [Q [hQ eT]]]] hcost]]]:=nu_flat_size_approximate nu hIF he'.
have hAf:=nu_flat_rect_flat hA.
have hSf:=nu_flat_rect_flat hS.
have hQf:=nu_flat_if_flat hQ.
have hBf:Flat m (bdU m S).
  by case: hSf=> J hJ; exists J; exact: flat_current_boundary_supported.
have hQn:=nu_flat_flat_natmul nu hQf.
have hAB:Flat m (A+bdU m S).
  by rewrite -[A](scale1r A); exact: flat_current_linear_combination.
have hD:nu_flat_decomposition fK nu (Push m T hT) (Push m A hAf)
    (Push m.+1 S hSf).
  split; first exact: rectifiable_current_lipschitz_pushforward.
  split; first exact: rectifiable_current_lipschitz_pushforward.
  exists (Push m Q hQf); split; first exact: nu_flat_push_integral_flat.
  have hT':Flat m (A+bdU m S+Q*+nu).
    by rewrite -[A+_](scale1r (A+_)); exact: flat_current_linear_combination.
  rewrite (nu_flat_push_congr hT hT' eT) (nu_flat_push_add hAB hQn hT').
  rewrite (nu_flat_push_natmul hQf) (nu_flat_push_add hAf hBf hAB).
  by rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n p m U V hU
    hV f hImage hLocal S hSf hBf).
apply: le_trans (nu_flat_size_lower hD) _.
apply: le_trans (leeD (nu_flat_push_mass hAf hA hB)
  (nu_flat_push_mass hSf hS hB)) _.
have hAm:MU m A\is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact: rectifiable_current_finite_mass hA.
have hSm:MU m.+1 S\is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact: rectifiable_current_finite_mass hS.
have ha0:0<=fine (MU m A) by apply: fine_ge0; exact: current_mass_nonnegative.
have hb0:0<=fine (MU m.+1 S).
  by apply: fine_ge0; exact: current_mass_nonnegative.
rewrite -(fineK hfin) in hcost.
move: hcost; rewrite -(fineK hAm) -(fineK hSm) -!EFinM -!EFinD.
rewrite !lee_fin !lte_fin=> hcost.
set a:=fine (MU m A) in ha0 hcost *; set b:=fine (MU m.+1 S) in hb0 hcost *.
set t:=fine (nu_flat_size K nu T) in hcost *.
have h1:L^+m*a<=c*a by exact: ler_wpM2r.
have h2':L^+m.+1*b<=c*b by exact: ler_wpM2r.
have h3:c*(a+b)<=c*(t+e/(c+1)) by apply: ler_wpM2l=> //; exact: ltW.
have h4:c*(e/(c+1))<=e.
  rewrite mulrCA; apply: ler_piMr; first exact: ltW.
  by rewrite ler_pdivrMr ?mul1r ?lerDl // ltr_wpDl.
rewrite !mulrDr in h3; lra.
Qed.

(** Source for [nu_flat_push_sub]: Federer 4.1.14, p. 371, f_#(T - S) =
    f_# T - f_# S; used in 4.2.26, p. 424.  Supporting lemma. *)
Lemma nu_flat_push_sub d (T S:CU d) (hT:Flat d T) (hS:Flat d S)
    (h:Flat d (T-S)):Push d (T-S) h=Push d T hT-Push d S hS.
Proof.
have hL:=@current_flat_lipschitz_pushforward_linear R h2 n p d U V hU hV f
  hImage hLocal (-1) S T hS hT.
rewrite (nu_flat_push_congr h (@flat_current_linear_combination R h2 n d U
  hU (-1) S T hS hT)); last by rewrite scaleN1r addrC.
by rewrite hL scaleN1r addrC.
Qed.

Variable m:nat.
Local Notation GU:=(@integral_flat_current_group R h2 n m U hU K).
Local Notation GV:=(@integral_flat_current_group R h2 p m V hV fK).
Local Notation incU:=(@integral_flat_current_inclusion R h2 n m U hU K).
Local Notation incV:=(@integral_flat_current_inclusion R h2 p m V hV fK).
Local Notation hGU:=(@integral_flat_current_group_laws R h2 n m U hU K).
Local Notation hGV:=(@integral_flat_current_group_laws R h2 p m V hV fK).

Let hmem z:IFU m (incU z):=additive_subgroup_representation_member hGU z.
Let hflat z:Flat m (incU z):=nu_flat_if_flat (hmem z).
Let hfull z:exists w,incV w=Push m (incU z) (hflat z):=
  additive_subgroup_representation_full hGV
    (nu_flat_push_integral_flat (hflat z) (hmem z)).

(** Source for [nu_flat_push_carrier]: Federer 4.2.26, p. 424, f_# on
    the carrier of F_(m,K)(U) with values in the carrier of
    F_(m,f(K))(V).  Definition. *)
Definition nu_flat_push_carrier (z:GU):GV:=projT1 (cid (hfull z)).

(** Source for [nu_flat_push_carrierE]: Federer 4.2.26, p. 424, the
    carrier image includes as f_# of the included chain.  Supporting
    lemma. *)
Lemma nu_flat_push_carrierE z:
  incV (nu_flat_push_carrier z)=Push m (incU z) (hflat z).
Proof. exact: projT2 (cid (hfull z)). Qed.

(** Source for [nu_flat_push_carrier_additive]: Federer 4.2.26, p. 424,
    f_# is a homomorphism of the carriers.  Supporting lemma. *)
Lemma nu_flat_push_carrier_additive z w:
  nu_flat_push_carrier (z-w)=nu_flat_push_carrier z-nu_flat_push_carrier w.
Proof.
apply: (additive_subgroup_representation_injective hGV).
rewrite raddfB !nu_flat_push_carrierE.
have hzw:Flat m (incU z-incU w) by rewrite -raddfB; exact: hflat.
rewrite (nu_flat_push_congr (hflat (z-w)) hzw (raddfB incU z w)).
exact: nu_flat_push_sub.
Qed.

HB.instance Definition _:=GRing.isZmodMorphism.Build GU GV
  nu_flat_push_carrier nu_flat_push_carrier_additive.

Variable L:R.
Hypothesis hLeast:
  @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.

(** Source for [nu_flat_push_carrier_bound]: Federer 4.2.26, p. 424, the
    estimate for f_# on the carriers.  Supporting lemma. *)
Lemma nu_flat_push_carrier_bound z:
  @nu_flat_group_size R h2 p V hV fK nu m (nu_flat_push_carrier z)<=
  current_lipschitz_flat_coefficient m L*
  @nu_flat_group_size R h2 n U hU K nu m z.
Proof.
rewrite -lee_fin EFinM !nu_flat_group_size_fineK nu_flat_push_carrierE.
exact: federer_4_2_26_pushforward_bound.
Qed.

Local Notation hsU:=(@nu_flat_group_size_is_pseudo_size R h2 n U hU K nu m).
Local Notation hsV:=(@nu_flat_group_size_is_pseudo_size R h2 p V hV fK nu m).

(** Source for [nu_flat_factor_push]: Federer 4.2.26, p. 424, the
    induced homomorphism "f_#: F^nu_(m,K)(U) -> F^nu_(m,f(K))(V)".
    Definition. *)
Definition nu_flat_factor_push:=
  @pseudo_size_factor_map R _ _ _ _ hsU hsV nu_flat_push_carrier.

(** Source for [federer_4_2_26_push_homomorphism]: Federer 4.2.26,
    p. 424, "therefore f_# ... induce[s] continuous homomorphisms f_#:
    F^nu_(m,K)(U) -> F^nu_(m,f(K))(V)".  Direct formalisation: the
    induced map sends the coset of T to the coset of f_# T, is additive,
    and is Lipschitzian with constant sup{Lip(f|K)^m, Lip(f|K)^(m+1)}. *)
Theorem federer_4_2_26_push_homomorphism:
  (forall z,nu_flat_factor_push (nu_flat_coset nu z)=
    nu_flat_coset nu (nu_flat_push_carrier z))/\
  (forall q1 q2,nu_flat_factor_push (q1-q2)=
    nu_flat_factor_push q1-nu_flat_factor_push q2)/\
  (forall q1 q2,@mdist R (nu_flat_factor_group h2 hV fK nu m)
    (nu_flat_factor_push q1) (nu_flat_factor_push q2)<=
    current_lipschitz_flat_coefficient m L*
    @mdist R (nu_flat_factor_group h2 hU K nu m) q1 q2).
Proof.
have hb:=nu_flat_push_carrier_bound.
split.
  by move=> z; exact: (@pseudo_size_factor_mapE R _ _ _ _ hsU hsV _ _ hb z).
split; first exact: (@pseudo_size_factor_map_additive R _ _ _ _ hsU hsV _ _ hb).
move=> q1 q2.
exact: (@pseudo_size_factor_map_lipschitz R _ _ _ _ hsU hsV _ _ hb).
Qed.

End NuFlatPushforward.
