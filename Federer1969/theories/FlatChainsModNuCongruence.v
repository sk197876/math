(** Federer (1969), 4.2.26, pp. 424–426: congruence modulo nu, the
    groups F^nu_m(U), spt^nu, the commutative diagram
      F_(m,K)(U)   --c-->  F_m(U)
          |                  |
      F^nu_(m,K)(U) -----> F^nu_m(U),
    the boundary homomorphism of F^nu_m(U) and the classes R^nu_m(U),
    I^nu_m(U), R^nu_(m,K)(U), I^nu_(m,K)(U).
    "We say that two integral flat chains T_1, T_2 in F_m(U) are
    congruent modulo nu ... if and only if F^nu_K(T_1 - T_2) = 0 for some
    compact subset K of U.  The resulting congruence classes are called
    m dimensional flat chains modulo nu; they are the cosets in the
    factorgroup F^nu_m(U) = F_m(U)/[F_m(U) cap {T: T = 0 mod nu}]."
    The factor group is the quotient of the library carrier of F_m(U) by
    the discrete pseudo size which is 0 on the currents congruent to 0
    and 1 elsewhere (FlatChainsModNuFactor.v); its null set is exactly
    the subgroup of currents congruent to 0. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic CurrentVariationSubadditive TopologicalGroupUP
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableCurrentNegate RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentMonotone
  IntegralCurrentUnionGroups IntegralCurrentUnionInclusions
  AdditiveSubgroupRepresentationUP IntegralCurrentGroupSpaces
  AdditiveSizeMetric FlatChainsModNuFactor FlatChainsModNuSize
  FlatChainsModNuGroup FlatChainsModNuBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PseudoSizeNullMap.
Variable R:realType.
Variables G1 G2:zmodType.
Variables (s1:G1->R) (s2:G2->R).
Hypotheses (hs1:is_pseudo_size s1) (hs2:is_pseudo_size s2).
Variable g:{additive G1->G2}.
Hypothesis hg:forall x,s1 x=0->s2 (g x)=0.

(** Source for [pseudo_size_null_map]: Federer 4.2.26, p. 425, "the
    commutative diagram of additive homomorphisms"; the abstract map of
    factor groups induced by a homomorphism mapping null elements to
    null elements.  Definition. *)
Definition pseudo_size_null_map (q:pseudo_size_factor_group hs1):
  pseudo_size_factor_group hs2:=pseudo_size_class hs2 (g (repr q)).

(** Source for [pseudo_size_null_mapE]: Federer 4.2.26, p. 425, the
    induced map sends the coset of x to the coset of g x.  Supporting
    lemma. *)
Lemma pseudo_size_null_mapE x:
  pseudo_size_null_map (pseudo_size_class hs1 x)=pseudo_size_class hs2 (g x).
Proof.
apply/(pseudo_size_class_eq hs2); rewrite -raddfB; apply: hg.
by apply/(pseudo_size_class_eq hs1); rewrite pseudo_size_class_repr.
Qed.

(** Source for [pseudo_size_null_map_additive]: Federer 4.2.26, p. 425,
    the induced map is a homomorphism.  Supporting lemma. *)
Lemma pseudo_size_null_map_additive p q:
  pseudo_size_null_map (p-q)=pseudo_size_null_map p-pseudo_size_null_map q.
Proof.
rewrite -[p]pseudo_size_class_repr -[q]pseudo_size_class_repr.
by rewrite -raddfB !pseudo_size_null_mapE !raddfB.
Qed.

End PseudoSizeNullMap.

Section NuCongruence.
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
Local Notation C d:=(@current_space R h2 n U hU d).
Local Notation bd d T:=(@current_boundary R h2 n d U hU T).
Local Notation RectIn E d T:=
  (@is_rectifiable_current_supported_in R h2 n d U hU E T).
Local Notation IFIn E d T:=
  (@is_integral_flat_current_supported_in R h2 n U hU d E T).
Local Notation GIF d T:=(@is_integral_flat_current R h2 n U hU d T).
Local Notation Fnu E d T:=(@nu_flat_size R h2 n U hU E nu d T).
Local Notation GG d:=(@global_integral_flat_current_group R h2 n d U hU).
Local Notation ginc d:=(@global_integral_flat_current_inclusion R h2 n d U hU).
Local Notation hGG d:=
  (@global_integral_flat_current_group_laws R h2 n d U hU).

(** Source for [nu_flat_size_mono]: Federer 4.2.26, p. 423, the
    definition of F^nu_K through R_(m,K)(U), R_(m+1,K)(U) and F_(m,K)(U),
    which increase with K (4.1.24, p. 380); hence F^nu_K decreases as K
    increases, as used on p. 425.  Supporting lemma. *)
Lemma nu_flat_size_mono (E E':Index) m (T:C m):
  (forall x,smooth_compact_carrier E x->smooth_compact_carrier E' x)->
  (Fnu E' m T<=Fnu E m T)%E.
Proof.
move=> hE; apply: le_ereal_inf_tmp=> _ [A [S [[hA [hS [Q [hQ eT]]]] ->]]].
apply: nu_flat_size_lower; split.
  exact: (@rectifiable_current_compact_monotone R h2 n U hU E E' hE m A hA).
split.
  exact: (@rectifiable_current_compact_monotone R h2 n U hU E E' hE m.+1 S
    hS).
exists Q; split=> //.
exact: (@integral_flat_current_compact_monotone R h2 n U hU E E' hE m Q hQ).
Qed.

(** Source for [nu_flat_size_finite_integral_flat]: Federer 4.2.26,
    p. 423, F^nu_K(T) is defined for T in F_(m,K)(U); a current with
    finite F^nu_K belongs to F_(m,K)(U).  Supporting lemma. *)
Lemma nu_flat_size_finite_integral_flat (E:Index) m (T:C m):
  (Fnu E m T< +oo)%E->IFIn E m T.
Proof.
move=> hF; apply: contrapT=> hT.
have hInf:(+oo<=Fnu E m T)%E.
  apply: le_ereal_inf_tmp=> c [A [S [[hA [hS [Q [hQ eT]]]] _]]].
  exfalso; apply: hT; rewrite eT.
  have hG:=@integral_flat_current_subgroup_supported R h2 n U hU E m.
  apply: (subgroup_mul hG); last exact: nu_flat_integral_flat_natmul.
  by exists A, S.
by move: hF; rewrite ltNge hInf.
Qed.

(** Source for [nu_congruent]: Federer 4.2.26, p. 424, "T_1 = T_2 mod
    nu, if and only if F^nu_K(T_1 - T_2) = 0 for some compact subset K
    of U".  Definition, for all currents; the condition forces
    T_1 - T_2 in F_(m,K)(U). *)
Definition nu_congruent m (T1 T2:C m):Prop:=
  exists E:Index,Fnu E m (T1-T2)=0.

(** Source for [federer_4_2_26_congruence_subgroup]: Federer 4.2.26,
    p. 424, "F_m(U) cap {T: T = 0 mod nu}" is the subgroup of F_m(U)
    whose cosets are the flat chains modulo nu.  Direct formalisation. *)
Theorem federer_4_2_26_congruence_subgroup m:
  is_subgroup (fun T S:C m=>T+S) (fun T=>-T) 0
    (fun T=>GIF m T/\nu_congruent T 0).
Proof.
have hGIF:=@integral_flat_current_union_subgroup R h2 n m U hU.
constructor.
- split; first exact: (subgroup_unit hGIF).
  exists (@smooth_compact_empty R X NX hNX U); rewrite subr0.
  exact: nu_flat_size_zero.
- move=> T S [hT [E hE]] [hS [E' hE']].
  split; first exact: (subgroup_mul hGIF hT hS).
  pose F:=smooth_compact_union E E'.
  exists F; rewrite subr0; rewrite subr0 in hE; rewrite subr0 in hE'.
  have hmono (E1 E2:Index) (Z:C m):
      (forall x,smooth_compact_carrier E1 x->smooth_compact_carrier E2 x)->
      Fnu E1 m Z=0->(Fnu E2 m Z<=0)%E.
    by move=> hE12 hZ; rewrite -hZ; exact: nu_flat_size_mono.
  have h1:=hmono E F T (@subsetUl _ (smooth_compact_carrier E)
    (smooth_compact_carrier E')) hE.
  have h2':=hmono E' F S (@subsetUr _ (smooth_compact_carrier E)
    (smooth_compact_carrier E')) hE'.
  have hTF:=nu_flat_size_finite_integral_flat (le_lt_trans h1 (ltry 0)).
  have hSF:=nu_flat_size_finite_integral_flat (le_lt_trans h2' (ltry 0)).
  apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
  apply: le_trans (federer_4_2_26_flat_size_subadditive nu hTF hSF) _.
  by rewrite -(adde0 0%E); exact: leeD.
- move=> T [hT [E hE]]; split; first exact: (subgroup_inv hGIF hT).
  exists E; rewrite subr0 nu_flat_size_opp; by rewrite subr0 in hE.
Qed.

(** Source for [nu_congruence_size]: Federer 4.2.26, p. 424, the
    factorgroup F^nu_m(U) = F_m(U)/[F_m(U) cap {T: T = 0 mod nu}]; the
    discrete pseudo size, 0 on the subgroup and 1 elsewhere, on the
    carrier of F_m(U).  Definition. *)
Definition nu_congruence_size m (z:GG m):R:=
  if pselect (nu_congruent (ginc m z) 0) then 0 else 1.

(** Source for [nu_congruence_size_zero_iff]: Federer 4.2.26, p. 424,
    the null set of the discrete pseudo size is the subgroup of currents
    congruent to 0.  Supporting lemma. *)
Lemma nu_congruence_size_zero_iff m (z:GG m):
  nu_congruence_size z=0<->nu_congruent (ginc m z) 0.
Proof.
rewrite /nu_congruence_size; case: pselect=> h; split=> //.
by move/eqP; rewrite oner_eq0.
Qed.

(** Source for [nu_congruence_size_is_pseudo_size]: Federer 4.2.26,
    p. 424, the congruence classes form a factor group.  Supporting
    lemma. *)
Lemma nu_congruence_size_is_pseudo_size m:
  is_pseudo_size (@nu_congruence_size m).
Proof.
have hsub:=federer_4_2_26_congruence_subgroup m.
have hmem z:GIF m (ginc m z):=additive_subgroup_representation_member
  (hGG m) z.
have hval (z:GG m):nu_congruence_size z=0\/nu_congruence_size z = 1.
  by rewrite /nu_congruence_size; case: pselect; [left|right].
have hge0 (z:GG m):0<=nu_congruence_size z by case: (hval z)=> ->.
have hle1 (z:GG m):nu_congruence_size z<=1.
  by case: (hval z)=> ->; rewrite ?ler01.
constructor=> //.
- apply/nu_congruence_size_zero_iff; rewrite raddf0.
  exact: (subgroup_unit hsub).2.
- move=> z; rewrite /nu_congruence_size raddfN.
  case: pselect=> h1; case: pselect=> h3 //; exfalso.
    apply: h3; have:=(subgroup_inv hsub (conj (subgroup_inv
      (@integral_flat_current_union_subgroup R h2 n m U hU) (hmem z)) h1)).2.
    by rewrite opprK.
  by apply: h1; exact: (subgroup_inv hsub (conj (hmem z) h3)).2.
- move=> x y.
  case: (hval x)=> hx; last by apply: le_trans (hle1 _) _; rewrite hx lerDl.
  case: (hval y)=> hy; last by apply: le_trans (hle1 _) _; rewrite hy lerDr.
  have ->:nu_congruence_size (x+y)=0; last by rewrite hx hy addr0.
  apply/nu_congruence_size_zero_iff; rewrite raddfD.
  move/nu_congruence_size_zero_iff: hx=> hx.
  move/nu_congruence_size_zero_iff: hy=> hy.
  exact: (subgroup_mul hsub (conj (hmem x) hx) (conj (hmem y) hy)).2.
Qed.

(** Source for [nu_flat_chain_group]: Federer 4.2.26, p. 424, "they are
    the cosets in the factorgroup F^nu_m(U) = F_m(U)/[F_m(U) cap
    {T: T = 0 mod nu}]".  Definition. *)
Definition nu_flat_chain_group m:zmodType:=
  pseudo_size_factor_group (nu_congruence_size_is_pseudo_size m).

(** Source for [nu_flat_chain_class]: Federer 4.2.26, p. 426, "(T)^nu in
    F^nu_m(U) ... the cosets of T", for T in F_m(U) given by its carrier
    element.  Definition. *)
Definition nu_flat_chain_class m (z:GG m):nu_flat_chain_group m:=
  pseudo_size_class (nu_congruence_size_is_pseudo_size m) z.

(** Source for [federer_4_2_26_chain_class_eq]: Federer 4.2.26, p. 424,
    the flat chains modulo nu are the congruence classes: two members of
    F_m(U) have the same coset in F^nu_m(U) if and only if they are
    congruent modulo nu.  Direct formalisation. *)
Theorem federer_4_2_26_chain_class_eq m (z w:GG m):
  nu_flat_chain_class z=nu_flat_chain_class w<->
  nu_congruent (ginc m z) (ginc m w).
Proof.
pose hs:=nu_congruence_size_is_pseudo_size m.
split=> h.
  have:=(pseudo_size_class_eq hs z w).1 h.
  move/nu_congruence_size_zero_iff; rewrite raddfB.
  by case=> E hE; exists E; rewrite subr0 in hE.
apply/(pseudo_size_class_eq hs); apply/nu_congruence_size_zero_iff.
by rewrite raddfB; case: h=> E hE; exists E; rewrite subr0.
Qed.

(** Source for [nu_support]: Federer 4.2.26, p. 425, "spt^nu(T) =
    cap {spt R: R in F_m(U), R = T mod nu}".  Definition. *)
Definition nu_support m (T:C m):set X:=
  [set x|forall Y:C m,GIF m Y->nu_congruent Y T->
    @current_support R h2 n U hU m Y x].

(** Source for [federer_4_2_26_support_subset]: Federer 4.2.26, p. 425,
    the definition of spt^nu(T) as an intersection over a family
    containing spt T.  Direct consequence of the definition: spt^nu(T)
    is contained in spt T whenever T in F_m(U). *)
Theorem federer_4_2_26_support_subset m (T:C m):
  GIF m T->nu_support T `<=` @current_support R h2 n U hU m T.
Proof.
move=> [E hE] x hx; apply: hx; first by exists E.
by exists E; rewrite subrr nu_flat_size_zero.
Qed.

Section Diagram.
Variable K:Index.
Variable m:nat.
Local Notation G:=(@integral_flat_current_group R h2 n m U hU K).
Local Notation inc:=(@integral_flat_current_inclusion R h2 n m U hU K).
Local Notation hG:=(@integral_flat_current_group_laws R h2 n m U hU K).
(** Source for [hglob]: F_(m,K)(U) c F_m(U), Federer 4.1.24, p. 381.
    Local abbreviation. *)
Let hglob z:GIF m (inc z):=
  ex_intro _ K (additive_subgroup_representation_member hG z).
(** Source for [hfull]: the carrier of F_m(U) represents every member,
    4.1.24, p. 381.  Local abbreviation. *)
Let hfull z:exists w,ginc m w=inc z:=
  additive_subgroup_representation_full (hGG m) (hglob z).

(** Source for [nu_flat_inclusion_carrier]: Federer 4.2.26, p. 425, the
    upper horizontal arrow "F_(m,K)(U) c-> F_m(U)" on the carriers.
    Definition. *)
Definition nu_flat_inclusion_carrier (z:G):GG m:=projT1 (cid (hfull z)).

(** Source for [nu_flat_inclusion_carrierE]: Federer 4.2.26, p. 425,
    the upper arrow is the inclusion.  Supporting lemma. *)
Lemma nu_flat_inclusion_carrierE z:
  ginc m (nu_flat_inclusion_carrier z)=inc z.
Proof. exact: projT2 (cid (hfull z)). Qed.

(** Source for [nu_flat_inclusion_carrier_additive]: Federer 4.2.26,
    p. 425, the upper arrow is an additive homomorphism.  Supporting
    lemma. *)
Lemma nu_flat_inclusion_carrier_additive z w:
  nu_flat_inclusion_carrier (z-w)=
  nu_flat_inclusion_carrier z-nu_flat_inclusion_carrier w.
Proof.
apply: (additive_subgroup_representation_injective (hGG m)).
by rewrite raddfB !nu_flat_inclusion_carrierE raddfB.
Qed.

(** Source for the instance: the upper arrow of the diagram on p. 425 is
    additive ([nu_flat_inclusion_carrier_additive]). *)
HB.instance Definition _:=GRing.isZmodMorphism.Build G (GG m)
  nu_flat_inclusion_carrier nu_flat_inclusion_carrier_additive.

Local Notation hs1:=(@nu_flat_group_size_is_pseudo_size R h2 n U hU K nu m).
Local Notation hs2:=(nu_congruence_size_is_pseudo_size m).

(** Source for [nu_flat_inclusion_null]: Federer 4.2.26, p. 425, a
    member of F_(m,K)(U) with F^nu_K(T) = 0 is congruent to 0 modulo nu.
    Supporting lemma. *)
Lemma nu_flat_inclusion_null z:
  @nu_flat_group_size R h2 n U hU K nu m z=0->
  nu_congruence_size (nu_flat_inclusion_carrier z)=0.
Proof.
move=> h0; apply/nu_congruence_size_zero_iff; exists K.
by rewrite subr0 nu_flat_inclusion_carrierE -(nu_flat_group_size_fineK nu z)
  h0.
Qed.

(** Source for [nu_flat_factor_inclusion]: Federer 4.2.26, p. 425, the
    lower horizontal arrow "F^nu_(m,K)(U) -> F^nu_m(U)".  Definition. *)
Definition nu_flat_factor_inclusion:=
  @pseudo_size_null_map R _ _ _ _ hs1 hs2 nu_flat_inclusion_carrier.

(** Source for [federer_4_2_26_diagram]: Federer 4.2.26, p. 425, "To
    each compact subset K of U corresponds the commutative diagram of
    additive homomorphisms F_(m,K)(U) c-> F_m(U), F^nu_(m,K)(U) ->
    F^nu_m(U)".  Direct formalisation: the upper arrow is the inclusion,
    the square commutes (the coset of T modulo F^nu_K maps to its
    congruence class), and the lower arrow is additive. *)
Theorem federer_4_2_26_diagram:
  (forall z,ginc m (nu_flat_inclusion_carrier z)=inc z)/\
  (forall z,nu_flat_factor_inclusion (nu_flat_coset nu z)=
    nu_flat_chain_class (nu_flat_inclusion_carrier z))/\
  (forall p q,nu_flat_factor_inclusion (p-q)=
    nu_flat_factor_inclusion p-nu_flat_factor_inclusion q).
Proof.
split; first exact: nu_flat_inclusion_carrierE.
split.
  by move=> z; exact: (@pseudo_size_null_mapE R _ _ _ _ hs1 hs2 _
    nu_flat_inclusion_null z).
exact: (@pseudo_size_null_map_additive R _ _ _ _ hs1 hs2 _
  nu_flat_inclusion_null).
Qed.

End Diagram.

(** Source for [nu_global_boundary_integral_flat]: Federer 4.1.24,
    p. 381, boundary F_m(U) c F_(m-1)(U), as used in 4.2.26, p. 426.
    Supporting lemma. *)
Lemma nu_global_boundary_integral_flat j (T:C j.+1):
  GIF j.+1 T->GIF j (bd j T).
Proof. by move=> [E hE]; exists E; exact: nu_flat_boundary_integral_flat. Qed.

Section ChainBoundary.
Variable j:nat.
(** Source for [hfullB]: boundary F_m(U) c F_(m-1)(U), Federer 4.1.24,
    p. 381.  Local abbreviation. *)
Let hfullB z:exists w,ginc j w=bd j (ginc j.+1 z):=
  additive_subgroup_representation_full (hGG j)
    (nu_global_boundary_integral_flat
      (additive_subgroup_representation_member (hGG j.+1) z)).

(** Source for [nu_chain_boundary_carrier]: Federer 4.2.26, p. 426, the
    boundary on the carriers of F_m(U) and F_(m-1)(U).  Definition. *)
Definition nu_chain_boundary_carrier (z:GG j.+1):GG j:=projT1 (cid (hfullB z)).

(** Source for [nu_chain_boundary_carrierE]: Federer 4.2.26, p. 426,
    the carrier boundary includes as the boundary.  Supporting lemma. *)
Lemma nu_chain_boundary_carrierE z:
  ginc j (nu_chain_boundary_carrier z)=bd j (ginc j.+1 z).
Proof. exact: projT2 (cid (hfullB z)). Qed.

(** Source for [nu_chain_boundary_carrier_additive]: Federer 4.2.26,
    p. 426, the boundary is a homomorphism of the carriers.  Supporting
    lemma. *)
Lemma nu_chain_boundary_carrier_additive z w:
  nu_chain_boundary_carrier (z-w)=
  nu_chain_boundary_carrier z-nu_chain_boundary_carrier w.
Proof.
apply: (additive_subgroup_representation_injective (hGG j)).
by rewrite raddfB !nu_chain_boundary_carrierE !raddfB.
Qed.

(** Source for the instance: the boundary on the carriers is additive
    ([nu_chain_boundary_carrier_additive]), 4.2.26, p. 426. *)
HB.instance Definition _:=GRing.isZmodMorphism.Build (GG j.+1) (GG j)
  nu_chain_boundary_carrier nu_chain_boundary_carrier_additive.

(** Source for [nu_chain_boundary_null]: Federer 4.2.26, p. 426, "for
    m > 0, boundary induces a homomorphism of F^nu_m(U) into
    F^nu_(m-1)(U)": T = 0 mod nu implies boundary T = 0 mod nu, by
    F^nu_K(boundary T) <= F^nu_K(T) (p. 424).  Supporting lemma. *)
Lemma nu_chain_boundary_null z:
  nu_congruence_size z=0->nu_congruence_size (nu_chain_boundary_carrier z)=0.
Proof.
move/nu_congruence_size_zero_iff=> [E hE]; apply/nu_congruence_size_zero_iff.
exists E; rewrite subr0 nu_chain_boundary_carrierE; rewrite subr0 in hE.
apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT -hE.
exact: federer_4_2_26_boundary_bound.
Qed.

(** Source for [nu_flat_chain_boundary]: Federer 4.2.26, p. 426, "For
    m > 0, boundary induces a homomorphism of F^nu_m(U) into
    F^nu_(m-1)(U), which we denote by the same symbol".  Definition. *)
Definition nu_flat_chain_boundary:=
  @pseudo_size_null_map R _ _ _ _ (nu_congruence_size_is_pseudo_size j.+1)
    (nu_congruence_size_is_pseudo_size j) nu_chain_boundary_carrier.

(** Source for [federer_4_2_26_chain_boundary]: Federer 4.2.26, p. 426,
    "For m > 0, boundary induces a homomorphism of F^nu_m(U) into
    F^nu_(m-1)(U)".  Direct formalisation: the induced map sends
    (T)^nu to (boundary T)^nu and is additive. *)
Theorem federer_4_2_26_chain_boundary:
  (forall z,nu_flat_chain_boundary (nu_flat_chain_class z)=
    nu_flat_chain_class (nu_chain_boundary_carrier z))/\
  (forall p q,nu_flat_chain_boundary (p-q)=
    nu_flat_chain_boundary p-nu_flat_chain_boundary q).
Proof.
split.
  by move=> z; exact: (@pseudo_size_null_mapE R _ _ _ _
    (nu_congruence_size_is_pseudo_size j.+1)
    (nu_congruence_size_is_pseudo_size j) _ nu_chain_boundary_null z).
exact: (@pseudo_size_null_map_additive R _ _ _ _
  (nu_congruence_size_is_pseudo_size j.+1)
  (nu_congruence_size_is_pseudo_size j) _ nu_chain_boundary_null).
Qed.

End ChainBoundary.

(** Source for [nu_rect_classes]: Federer 4.2.26, p. 426, "R^nu_m(U) =
    {(T)^nu: T in R_m(U)}".  Definition. *)
Definition nu_rect_classes m:set (nu_flat_chain_group m):=
  [set t|exists z,@is_rectifiable_current R h2 n U hU m (ginc m z)/\
    t=nu_flat_chain_class z].

(** Source for [nu_integral_classes]: Federer 4.2.26, p. 426,
    "I^nu_m(U) = R^nu_m(U) cap {tau: boundary tau in R^nu_(m-1)(U)};
    we also define I^nu_0(U) = R^nu_0(U)".  Definition. *)
Definition nu_integral_classes m:set (nu_flat_chain_group m):=
  match m as d return set (nu_flat_chain_group d) with
  |0%N=>@nu_rect_classes 0
  |j.+1=>[set t|@nu_rect_classes j.+1 t/\
    @nu_rect_classes j (nu_flat_chain_boundary t)]
  end.

(** Source for [nu_rect_classes_in]: Federer 4.2.26, p. 426,
    "Similarly we construct groups R^nu_(m,K)(U)", the cosets (T)^nu_K
    of the members T of R_(m,K)(U).  Definition. *)
Definition nu_rect_classes_in (K:Index) m:
  set (@nu_flat_factor_group R h2 n U hU K nu m):=
  [set t|exists z,RectIn K m (@integral_flat_current_inclusion R h2 n m U hU
    K z)/\t=nu_flat_coset nu z].

(** Source for [nu_integral_classes_in]: Federer 4.2.26, p. 426,
    "Similarly we construct groups ... I^nu_(m,K)(U)".  Definition. *)
Definition nu_integral_classes_in (K:Index) m:
  set (@nu_flat_factor_group R h2 n U hU K nu m):=
  match m as d return set (@nu_flat_factor_group R h2 n U hU K nu d) with
  |0%N=>@nu_rect_classes_in K 0
  |j.+1=>[set t|@nu_rect_classes_in K j.+1 t/\
    @nu_rect_classes_in K j (@nu_flat_factor_boundary R h2 n U hU K nu j t)]
  end.

End NuCongruence.
