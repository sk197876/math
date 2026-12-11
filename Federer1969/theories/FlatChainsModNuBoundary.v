(** Federer (1969), 4.2.26, p. 424: "F^nu_K(boundary T) <= F^nu_K(T) in
    case m > 0; therefore ... boundary induces continuous homomorphisms
    boundary: F^nu_(m,K)(U) -> F^nu_(m-1,K)(U) in case m > 0".  A
    decomposition T = R + boundary S + nu Q gives boundary T = 0 +
    boundary R + nu boundary Q.  The induced map is the abstract factor
    map of FlatChainsModNuFactor.v applied to the boundary on the
    carriers of F_(m,K)(U).  Positive dimension is written j.+1. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySquared
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  TopologicalGroupUP RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses IntegralCurrentClassesUP IntegralCurrentAlgebra
  AdditiveSubgroupRepresentationUP IntegralCurrentGroupSpaces
  AdditiveSizeMetric FlatChainsModNuFactor FlatChainsModNuSize
  FlatChainsModNuGroup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatBoundary.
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
Local Notation Fnu:=(fun d=>@nu_flat_size R h2 n U hU K nu d).
Local Notation G:=(fun d=>@integral_flat_current_group R h2 n d U hU K).
Local Notation inc:=(fun d=>
  @integral_flat_current_inclusion R h2 n d U hU K).
Local Notation hG:=(fun d=>@integral_flat_current_group_laws R h2 n d U hU K).

(** Source for [nu_flat_boundary_integral_flat]: Federer 4.1.24, p. 381,
    boundary F_(m,K)(U) is contained in F_(m-1,K)(U), as used in 4.2.26,
    p. 424.  Supporting lemma. *)
Lemma nu_flat_boundary_integral_flat j (Q:C j.+1):
  IF j.+1 Q->IF j (bd j Q).
Proof.
move=> [A [S [hA [hS ->]]]]; exists 0, A; split.
  exact: rectifiable_current_zero.
by split=> //; rewrite raddfD /= current_boundary_squared addr0 add0r.
Qed.

(** Source for [federer_4_2_26_boundary_bound]: Federer 4.2.26, p. 424,
    "F^nu_K(boundary T) <= F^nu_K(T) in case m > 0".  Direct
    formalisation, for every current T of dimension m = j + 1. *)
Theorem federer_4_2_26_boundary_bound j (T:C j.+1):
  (Fnu j (bd j T)<=Fnu j.+1 T)%E.
Proof.
apply: le_ereal_inf_tmp=> _ [A [S [[hA [hS [Q [hQ eT]]]] ->]]].
have hD:nu_flat_decomposition K nu (bd j T) 0 A.
  split; first exact: rectifiable_current_zero.
  split=> //; exists (bd j Q); split.
    exact: nu_flat_boundary_integral_flat.
  by rewrite eT !raddfD raddfMn /= current_boundary_squared addr0 add0r.
apply: le_trans (nu_flat_size_lower hD) _.
rewrite current_mass_zero add0e; apply: leeDl.
exact: current_mass_nonnegative.
Qed.

Variable j:nat.
Let hmem z:IF j.+1 (inc j.+1 z):=additive_subgroup_representation_member
  (hG j.+1) z.
Let hfull z:exists w,inc j w=bd j (inc j.+1 z):=
  additive_subgroup_representation_full (hG j)
    (nu_flat_boundary_integral_flat (hmem z)).

(** Source for [nu_flat_boundary_carrier]: Federer 4.2.26, p. 424, the
    boundary on the carrier of F_(m,K)(U) with values in the carrier of
    F_(m-1,K)(U).  Definition. *)
Definition nu_flat_boundary_carrier (z:G j.+1):G j:=projT1 (cid (hfull z)).

(** Source for [nu_flat_boundary_carrierE]: Federer 4.2.26, p. 424, the
    carrier boundary includes as the boundary of the included current.
    Supporting lemma. *)
Lemma nu_flat_boundary_carrierE z:
  inc j (nu_flat_boundary_carrier z)=bd j (inc j.+1 z).
Proof. exact: projT2 (cid (hfull z)). Qed.

(** Source for [nu_flat_boundary_carrier_additive]: Federer 4.2.26,
    p. 424, the boundary is a homomorphism of the carriers.  Supporting
    lemma. *)
Lemma nu_flat_boundary_carrier_additive z w:
  nu_flat_boundary_carrier (z-w)=
  nu_flat_boundary_carrier z-nu_flat_boundary_carrier w.
Proof.
apply: (additive_subgroup_representation_injective (hG j)).
by rewrite raddfB !nu_flat_boundary_carrierE !raddfB.
Qed.

HB.instance Definition _:=GRing.isZmodMorphism.Build (G j.+1) (G j)
  nu_flat_boundary_carrier nu_flat_boundary_carrier_additive.

Local Notation hs:=(fun d=>@nu_flat_group_size_is_pseudo_size R h2 n U hU K
  nu d).

(** Source for [nu_flat_boundary_carrier_bound]: Federer 4.2.26, p. 424,
    "F^nu_K(boundary T) <= F^nu_K(T)" on the carriers.  Supporting
    lemma. *)
Lemma nu_flat_boundary_carrier_bound z:
  @nu_flat_group_size R h2 n U hU K nu j (nu_flat_boundary_carrier z)<=
  1*@nu_flat_group_size R h2 n U hU K nu j.+1 z.
Proof.
rewrite mul1r -lee_fin !nu_flat_group_size_fineK nu_flat_boundary_carrierE.
exact: federer_4_2_26_boundary_bound.
Qed.

(** Source for [nu_flat_factor_boundary]: Federer 4.2.26, p. 424, the
    induced homomorphism "boundary: F^nu_(m,K)(U) -> F^nu_(m-1,K)(U)".
    Definition. *)
Definition nu_flat_factor_boundary:=
  @pseudo_size_factor_map R _ _ _ _ (hs j.+1) (hs j) nu_flat_boundary_carrier.

(** Source for [federer_4_2_26_boundary_homomorphism]: Federer 4.2.26,
    p. 424, "boundary induce[s] continuous homomorphisms boundary:
    F^nu_(m,K)(U) -> F^nu_(m-1,K)(U) in case m > 0".  Direct
    formalisation: the induced map sends the coset of T to the coset of
    boundary T, is additive and is 1-Lipschitz for the metrics F^nu_K. *)
Theorem federer_4_2_26_boundary_homomorphism:
  (forall z,nu_flat_factor_boundary (nu_flat_coset nu z)=
    nu_flat_coset nu (nu_flat_boundary_carrier z))/\
  (forall p q,nu_flat_factor_boundary (p-q)=
    nu_flat_factor_boundary p-nu_flat_factor_boundary q)/\
  (forall p q,@mdist R (nu_flat_factor_group h2 hU K nu j)
    (nu_flat_factor_boundary p) (nu_flat_factor_boundary q)<=
    @mdist R (nu_flat_factor_group h2 hU K nu j.+1) p q).
Proof.
have hb:=nu_flat_boundary_carrier_bound.
split.
  by move=> z; exact: (@pseudo_size_factor_mapE R _ _ _ _ (hs j.+1) (hs j)
    _ 1 hb z).
split.
  exact: (@pseudo_size_factor_map_additive R _ _ _ _ (hs j.+1) (hs j)
    _ 1 hb).
move=> p q; rewrite -[X in _<=X]mul1r.
exact: (@pseudo_size_factor_map_lipschitz R _ _ _ _ (hs j.+1) (hs j)
  _ 1 hb).
Qed.

End NuFlatBoundary.
