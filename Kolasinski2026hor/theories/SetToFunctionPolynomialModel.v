(** Kolasiński, Lemma 10.11. Parametrise Santilli's polynomial
    model by orthonormal coordinates on its tangent plane. The
    transverse projection has an injective differential at the
    centre, and the model has a continuous left inverse. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct TensorUP Hom Bilinear
  InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness InnerProductLaws InnerProductRestriction
  InnerRestrictedNorm Adjoint AdjointCriteria AdjointLaws RealNormUP OrthogonalMaps GrassmannSubspaces ModuleQuotient
  SubspaceCarrier FiniteCoordinates MetricSubsetBackground
  NormRegularity NormRegularityOperations NormRegularityLinearMaps NormClassOneUP NormOpenDomainLaws
  NormFiniteLinearBound NormDifferentialUP NormDifferentialLinear NormDifferentialChain NormDifferentialLocal
  NormDifferentialDirectional
  NormDifferentialArithmetic NormDifferentialFiniteCalculus NormClassOneLinearPostcompose
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP
  PolynomialFunctions PolynomialLinearComposition FiniteInnerPolynomialSmoothness EuclideanClassZeroContinuity.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors
  AllardOrthogonalComplement AllardProjectionFormula.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolynomialModel.
Variables (R : realType) (m n : nat) (T : projection_grassmann R n m) (m_n : (m <= n)%N).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation S := (set_val T : Hom (E n) (E n)).
Local Notation C := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation hC := (orthogonal_projector_perp_is_orthogonal_projector m_n hS).
Local Notation U := (grassmann_val (orthogonal_projector_image hS)).
Local Notation W := (grassmann_val (orthogonal_projector_image hC)).
Local Notation V := (subspace_space U).
Local Notation Z := (subspace_space W).
Local Notation IV := (restricted_inner_productP (IP n) U).
Local Notation IZ := (restricted_inner_productP (IP n) W).
Local Notation NV := (inner_norm IV).
Local Notation NZ := (inner_norm IZ).
Local Notation hV := (inner_norm_real_norm IV).
Local Notation hZ := (inner_norm_real_norm IZ).

Variables (P : PolynomialFunction V Z) (a : E n) (p : Hom (E n) (E m)).
Local Notation model := (@santilli_3_8_polynomial_graph R n m T m_n P).
Local Notation M := ((fun z : X n => (a+z : X n)) @` model).

Theorem mk2_10_11_polynomial_model_coordinates :
  P 0 = 0 -> has_norm_differential NV NZ setT P 0 0 ->
  (forall z, S z = z -> p z = 0 -> z = 0) ->
  exists (J : E m -> E n) (Dp : E m -> Hom (E m) (E m)),
    J 0 = a /\ (fun u : X m => (J u : X n)) @` setT = M /\ closed M /\
      norm_class_all_orders (hN m) (hN n) setT J /\
      is_norm_class_one_field (N m) (N m) setT (fun u => p (J u)) Dp /\
      injective (Dp 0) /\ forall u, N m u <= N n (J u-a).
Proof.
move=> P0 DP0 transverse.
have [frame [j [_ _ orthogonal_j _ [Sj fixed_j]]]] := orthogonal_projector_frame_map hS.
pose b := inner_adjoint (IP m) (IP n) (@coordinate_basisP R m) j.
have jK : cancel j b := (orthogonal_iff_adjoint_left_inverse (IP m)
  (inner_adjointP (IP m) (IP n) (@coordinate_basisP R m) j)).1 orthogonal_j.
pose lift := linear_comp (subspace_retraction U) j.
have liftE u : subspace_val (lift u) = j u.
  apply: subspace_retraction_on; apply/(orthogonal_projector_imageE hS (j u)).
  by exists (j u); rewrite fixed_j.
have lift_onto u : lift (b (subspace_val u)) = u.
  apply: subspace_val_injective; rewrite liftE -Sj.
  have [v <-] := (orthogonal_projector_imageE hS (subspace_val u)).1 (subspace_valP u).
  exact: orthogonal_projector_idempotent hS v.
pose inc := subspace_inclusion W.
pose normal (u : E m) := inc (P (lift u)).
pose J (u : E m) := a+j u+normal u.
have lift0 : lift 0 = 0 := linear0 lift.
have J0 : J 0 = a by rewrite /J /normal lift0 P0 !linear0 !addr0.
have image_J : (fun u : X m => (J u : X n)) @` setT = M.
  apply/seteqP; split.
  - move=> z [u _ <-]; exists (j u+normal u).
    + exists (lift u); first exact I.
      by rewrite liftE.
    by rewrite /J addrA.
  - move=> z [v [u _ <-] <-]; exists (b (subspace_val u)); first exact I.
    have base : j (b (subspace_val u)) = subspace_val u by rewrite -(liftE (b (subspace_val u))) lift_onto.
    by rewrite /J /normal base lift_onto addrA.
have normal_P : is_polynomial_function normal.
  have P_poly : is_polynomial_function (P : V -> Z).
    apply/asboolP; exact: polynomial_function_proof P.
  have lifted := @polynomial_linear_precompose R (E m) V Z lift P P_poly.
  exact: (@polynomial_linear_postcompose R (E m) Z (E n) inc _ lifted).
pose B := @PolynomialMap R (E m) (E n) normal (introT (asboolP _) normal_P).
pose Jlin := hom_of_linear j.
have Jlin_bound := @norm_finite_linear_bounded R (E m) (E n) (N m) (N n) (hN m) (hN n)
  m _ (@coordinate_basisP R m) Jlin.
have p_bound := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m)
  n _ (@coordinate_basisP R n) p.
have hInt (u : E m) (_ : setT u) := norm_full_domain_interior (N m) u.
have smooth_B : norm_class_all_orders (hN m) (hN n) setT normal.
  exact: (@finite_inner_polynomial_smooth R (E m) (E n) _ (IP m) (N n) (hN n) m
    _ (@coordinate_basisP R m) _ _ _
    (fun i => @ContinuousMultilinear.laws R i (E m) (E n) (N m) (N n) (hN m) (hN n))
    setT hInt B).
have smooth_J : norm_class_all_orders (hN m) (hN n) setT J.
  move=> k; apply: norm_class_add _ (smooth_B k).
  apply: norm_class_add (@norm_class_constant R (E m) (E n) (N m) (N n) (hN m) (hN n) setT a k hInt) _.
  exact: (@norm_class_linear R (E m) (E n) (N m) (N n) (hN m) (hN n) setT Jlin k hInt Jlin_bound).
have lift_bound : norm_bounded_linear (N m) NV (hom_of_linear lift).
  exists 1; split; first exact: ler01.
  by move=> u; rewrite mul1r hom_of_linearE restricted_inner_normE liftE (orthogonal_map_norm (IP m) (IP n) orthogonal_j).
have inc_bound : norm_bounded_linear NZ (N n) (hom_of_linear inc).
  exists 1; split; first exact: ler01.
  by move=> v; rewrite mul1r hom_of_linearE restricted_inner_normE.
have dlift := @norm_differential_linear R (E m) V (N m) NV (hN m) hV setT 0 (hom_of_linear lift) (hInt 0 I) lift_bound.
have dP : has_norm_differential NV NZ setT P (lift 0) 0 by rewrite lift0.
have dNormal := @norm_differential_chain R (E m) V Z (N m) NV NZ (hN m) hV hZ
  setT setT lift P 0 (hom_of_linear lift) 0 dlift dP.
have dNormal0 : has_norm_differential (N m) (N n) setT normal 0 0.
  have comp := norm_differential_postcompose (hN m) dNormal inc_bound.
  have zero : hom_comp (hom_of_linear inc) (hom_comp (0 : Hom V Z) (hom_of_linear lift)) = 0.
    by apply: hom_ext=> u; rewrite !hom_compE !hom_zeroE (lin0 (hom_linear _)).
  rewrite zero in comp.
  exact: (norm_differential_restrict (fun _ _ => conj I I) (hInt 0 I) comp).
have dLinear := @norm_differential_linear R (E m) (E n) (N m) (N n) (hN m) (hN n)
  setT 0 Jlin (hInt 0 I) Jlin_bound.
have dConstant := @norm_differential_constant R (E m) (E n) (N m) (N n) (hN m) (hN n) setT 0 a (hInt 0 I).
have dJ0 := norm_differential_add (hN n) (norm_differential_add (hN n) dConstant dLinear) dNormal0.
rewrite add0r addr0 in dJ0.
have [DJ DJ_field] := (norm_class_firstP (hN m) (hN n) setT J).1 (smooth_J 1%N).
have DJ0 : DJ 0 = Jlin := norm_differential_unique (hN m) (hN n) (norm_class_one_differential DJ_field I) dJ0.
pose Dp u := hom_comp p (DJ u).
have Dp_field := norm_class_one_linear_postcompose (hN m) (hN m) DJ_field p_bound.
have Dp_inj : injective (Dp 0).
  move=> u v same; apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (@orthogonal_map_injective R (E m) (E n) _ _ (IP m) (IP n) j orthogonal_j).
  rewrite linear0; apply: transverse; first exact: fixed_j.
  move: same; rewrite /Dp DJ0 !hom_compE !hom_of_linearE=> same.
  change (p (j (u-v)) = 0).
  have Jdiff : j (u-v) = j u-j v by rewrite linearB.
  by rewrite Jdiff (linB (hom_linear p)) same subrr.
have S_normal u : S (normal u) = 0.
  have [v value] := (orthogonal_projector_imageE hC (normal u)).1 (subspace_valP (P (lift u))).
  rewrite -value.
  exact (@orthogonal_projector_perp_annihilates R (E n) _ (IP n) n _ (@coordinate_basisP R n) m S hS v).
have S_J u : S (J u-a) = j u.
  have shift : J u-a = j u+normal u.
    by rewrite /J -[a+j u+normal u]addrA [a+(j u+normal u)]addrC addrK.
  by rewrite shift (linD (hom_linear S)) fixed_j S_normal addr0.
have noncontracting u : N m u <= N n (J u-a).
  have square := allard_2_3_2 hS (J u-a).
  have cauchy := inner_cauchy_upper (IP n) (S (J u-a)) (J u-a).
  have S_nonnegative := inner_norm_nonnegative (IP n) (S (J u-a)).
  have norm_nonnegative := inner_norm_nonnegative (IP n) (J u-a).
  have bound : N n (S (J u-a)) <= N n (J u-a) by rewrite -square in cauchy; nra.
  by rewrite S_J (orthogonal_map_norm (IP m) (IP n) orthogonal_j) in bound.
pose left z := b (S (z-a)).
have leftK : cancel J left by move=> u; rewrite /left S_J jK.
have closed_M : closed M.
  have fixed : M = [set z : X n | z = J (left z)].
    rewrite -image_J; apply/seteqP; split.
    - move=> z [u _ <-]; change (J u = J (left (J u))).
      by rewrite leftK.
    - move=> z fixed; exists (left z); first exact I.
      exact: esym fixed.
  pose L := hom_comp (hom_of_linear b) S.
  have Lbound := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m)
    n _ (@coordinate_basisP R n) L.
  have id_bound : norm_bounded_linear (N n) (N n) (hom_of_linear (linear_id (E n))).
    by exists 1; split=> // z; rewrite hom_of_linearE mul1r.
  have int_n (z : E n) (_ : setT z) := norm_full_domain_interior (N n) z.
  have id_class := @norm_class_linear R (E n) (E n) (N n) (N n) (hN n) (hN n)
    setT (hom_of_linear (linear_id (E n))) 0%N int_n id_bound.
  have offset := @norm_class_constant R (E n) (E n) (N n) (N n) (hN n) (hN n) setT (-a) 0%N int_n.
  have class_l : norm_class (hN n) (hN m) setT left 0%N.
    have shifted := norm_class_add id_class offset.
    have comp := @norm_class_postcompose_linear R (E n) (E n) (E m) (N n) (N n) (N m)
      (hN n) (hN n) (hN m) setT (fun z=>z-a) L 0%N Lbound shifted.
    apply: (norm_class_domain_agreement _ comp)=> z _.
    by rewrite /left /L hom_compE !hom_of_linearE.
  have comp := @norm_class_compose_on R (E n) (E m) (E n) (N n) (N m) (N n)
    (hN n) (hN m) (hN n) setT setT left J 0%N (fun _ _=>I) class_l (smooth_J 0%N).
  have distance_zero := euclidean_class_zero_continuous (norm_class_continuous (norm_class_subtract id_class comp)).
  have equality : [set z : X n | z = J (left z)] = (fun z : X n => (z-J (left z) : X n)) @^-1` [set 0].
    apply/seteqP; split=> z.
    - change (z = J (left z) -> z-J (left z) = 0).
      by move=> same; apply/eqP; rewrite subr_eq0; apply/eqP.
    - change (z-J (left z) = 0 -> z = J (left z)).
      by move=> /eqP; rewrite subr_eq0=> /eqP.
  rewrite fixed equality.
  have zero_closed : closed [set (0:X n)] :=
    compact_closed (@metric_hausdorff R (X n)) (@compact_set1 (X n) (0:X n)).
  apply: preimage_closed zero_closed=> z _.
  exact: distance_zero z.
by exists J,Dp; repeat split=> //.
Qed.

End PolynomialModel.
