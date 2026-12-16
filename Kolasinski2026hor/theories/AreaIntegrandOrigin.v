(** MK2, Remark 7.3. The actual first differential at zero vanishes
    and the second differential is the Euclidean Hom inner product.
    The line Taylor coefficients read off from the exterior powers
    give the diagonal, and polarization gives the mixed pairing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals
  classical_sets lra ring fingroup perm.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerProductUP InnerProductLaws Bilinear
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormClassOneUP NormRegularity
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP NormHigherDifferentialFirst NormHigherDifferentialSymmetry
  NormSmoothFields NormTaylorLineRemainder NormTaylorLineValues NormLittleOPower
  PolynomialFiniteOrderComparison FiniteArgumentPermutation
  FamilyUpdate TensorFamilyUP TensorFamilyBinary.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth AreaIntegrandLineExpansion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Origin.
Variable R : realType.
Variables m n : nat.
Local Notation H := (Hom (R_n R m.+1) (R_n R n)).
Local Notation Phi := (@mk2_7_2_area_integrand R m.+1 n).
Local Notation B := (@euclidean_hom_inner_product R m.+1 n).
Local Notation hB := (@euclidean_hom_inner_productP R m.+1 n).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun k => @ContinuousMultilinear.space R k H R^o N NS hN hNS).
Local Notation ev := (fun k => @ContinuousMultilinear.evaluation R k H R^o N NS hN hNS).
Local Notation ZN := (fun k => @ContinuousMultilinear.norm R k H R^o N NS hN hNS).
Local Notation hZ := (fun k => @ContinuousMultilinear.laws R k H R^o N NS hN hNS).

(** Source for [area_integrand_origin_directional_fields]: MK2,
    Remark 7.3. Compare the order-two Taylor polynomial along a line
    with the quadratic determined by the exterior formula. *)
Lemma area_integrand_origin_directional_fields (D : forall j, H -> Z j) :
  (forall j x, has_norm_higher_differential N ev ZN setT Phi j x (D j x)) ->
  norm_class_zero N (ZN 2%N) setT (D 2%N) ->
  forall L,
    ev 1%N [ffun _ : 'I_1 => L] (D 1%N 0) = 0 /\
    ev 2%N [ffun _ : 'I_2 => L] (D 2%N 0) = B L L.
Proof.
move=> hD hC L.
have hClass := @mk2_7_2_area_integrand_smooth R m.+1 n.
have hR := @norm_taylor_line_little_o_fields R H R^o N NS hN hNS
  Z ev ZN hZ setT Phi D 2%N 0 L I (norm_class_continuous (hClass 0%N))
  (fun j _ x _ => hD j x) hC.
pose c j := ((j`!)%:R)^-1 *: ev j [ffun _ : 'I_j => L] (D j 0).
pose d j : R^o := if j is 0%N then 1 else if j is 2%N then B L L / 2 else 0.
have hc : @norm_little_o_power R R^o NS
    (fun t => Phi (t *: L) - \sum_(j < 3) t ^+ j *: c j) 2.
  move=> e he; have [r [hr hBound]] := hR e he.
  exists r; split=> // t ht.
  have h := hBound t ht.
  by rewrite add0r (norm_taylor_value_on_line hZ) in h.
have hd : @norm_little_o_power R R^o NS
    (fun t => Phi (t *: L) - \sum_(j < 3) t ^+ j *: d j) 2.
  have h := area_integrand_quadratic_line_remainder L.
  move=> e he; have [r [hr hBound]] := h e he.
  exists r; split=> // t ht.
  have heq : (\sum_(j < 3) t ^+ j *: d j) = 1 + t ^+ 2 * (B L L / 2).
    rewrite !big_ord_recl big_ord0 /= /d expr0 scale1r scaler0 !addr0.
    change (1 + (0 + t ^+ 2 * (B L L / 2)) = 1 + t ^+ 2 * (B L L / 2)).
    by rewrite add0r.
  by rewrite heq; exact: hBound.
have h := @finite_power_initial_asymptotic_coefficients_unique R R^o NS hNS
  2%N 3%N (fun t => Phi (t *: L)) c d hc hd.
have h1 := h 1%N isT isT.
have h2 := h 2%N isT isT.
split.
- by move: h1; rewrite /c /d /= invr1 scale1r.
- have ht : (2 : R) != 0 by rewrite pnatr_eq0.
  apply: (mulfI (invr_neq0 ht)).
  change ((2 : R)^-1 * ev 2%N [ffun _ : 'I_2 => L] (D 2%N 0) = (2 : R)^-1 * B L L).
  rewrite [RHS]mulrC; exact: h2.
Qed.

Local Notation two u v := ([ffun i : 'I_2 => if i == ord0 then u else v]).

Lemma area_hessian_slot_cases (i : 'I_2) : i = ord0 \/ i = ord_max.
Proof.
refine (@ord2_rect (fun j : 'I_2 => j = ord0 \/ j = ord_max) _ _ i).
- by left.
- right; exact: val_inj.
Qed.

(** Source for [area_hessian_bilinear]: MK2, Remark 7.3.
    A two-slot evaluation is bilinear in the two original directions. *)
Lemma area_hessian_bilinear (A : Z 2%N) : bilinear (fun u v => ev 2%N (two u v) A).
Proof.
have hslot := continuous_multilinear_evaluation (hZ 2%N) A.
have hleft (u v w : H) :
    @family_with 2 (fun _ => H) (two u v) ord0 w = two w v.
  apply/ffunP=> i; case: (eqVneq i ord0)=> [->|hi].
  - by rewrite family_with_in ffunE eqxx.
  - have hne : ord0 != i by rewrite eq_sym.
    by rewrite (family_with_out _ _ hne) !ffunE (negbTE hi).
have hright (u v w : H) :
    @family_with 2 (fun _ => H) (two u v) ord_max w = two u w.
  apply/ffunP=> i; case: (eqVneq i ord_max)=> [->|hi].
  - by rewrite family_with_in ffunE.
  - have -> : i = ord0 by case: (area_hessian_slot_cases i) hi=>// ->; rewrite eqxx.
    by rewrite family_with_out // !ffunE eqxx.
split.
- move=> v c u w.
  have h := hslot (two u v) ord0 c u w.
  by rewrite !hleft in h.
- move=> u c v w.
  have h := hslot (two u v) ord_max c v w.
  by rewrite !hright in h.
Qed.

(** Source for [mk2_7_3_area_origin_differentials]: the three actual
    values in MK2 Remark 7.3 on the Euclidean space of linear maps. *)
Theorem mk2_7_3_area_origin_differentials :
  Phi 0 = 1 /\
  has_norm_differential N NS setT Phi 0 0 /\
  exists A : Z 2%N,
    has_norm_higher_differential N ev ZN setT Phi 2%N 0 A /\
    forall u v, ev 2%N (two u v) A = B u v.
Proof.
have hClass := @mk2_7_2_area_integrand_smooth R m.+1 n.
have [D hD] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT Phi hClass.
have hActual j x := (hD j).1 x I.
have hDiag := @area_integrand_origin_directional_fields D hActual (hD 2%N).2.
split; first exact: area_integrand_origin.
split.
  have h := (@norm_higher_differential_first R H R^o N NS hN hNS
    Z ev ZN hZ setT Phi 0 (D 1%N 0)).1 (hActual 1%N 0).
  suff he : continuous_multilinear_one_operator (hZ 1%N) (D 1%N 0) = 0.
    by rewrite he in h.
  apply: hom_ext=> L.
  exact: (hDiag L).1.
exists (D 2%N 0); split; first exact: hActual.
pose F u v := ev 2%N (two u v) (D 2%N 0).
have hF : bilinear F := area_hessian_bilinear (D 2%N 0).
have hf x : F x x = B x x.
  have hx : two x x = [ffun _ : 'I_2 => x].
    apply/ffunP=>i; by rewrite !ffunE if_same.
  rewrite /F hx; exact: (hDiag x).2.
have hs u v : F v u = F u v.
  have hswap : finite_argument_permutation (tperm ord0 ord_max) (two u v) = two v u.
    apply/ffunP=> i; case: (area_hessian_slot_cases i)=> ->;
      by rewrite /finite_argument_permutation !ffunE ?tpermL ?tpermR.
  have h := @norm_higher_differential_symmetric R H R^o N NS hN hNS
    Z ev ZN hZ setT Phi 2%N 0 (D 2%N 0) (hActual 2%N 0)
    (tperm ord0 ord_max) (two u v).
  by rewrite hswap in h.
move=> u v; change (F u v = B u v).
have h := hf (u+v).
rewrite (bilDl hF) !(bilDr hF) !hf (hs u v) in h.
have hBil : @bilinear R H H R^o B := inner_bilinear hB.
rewrite (bilDl hBil) !(bilDr hBil) (inner_symmetric hB v u) in h.
lra.
Qed.
End Origin.
