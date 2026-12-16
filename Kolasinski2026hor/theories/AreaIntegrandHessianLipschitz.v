(** MK2, Lemma 7.6. The third differential of the modified
    area integrand vanishes outside its quadratic region. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomInnerCharts HomCompositionDeterminant
  InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity NormSmoothFields
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed
  ContinuousMultilinearGroupingFamily ContinuousMultilinearOne ContinuousOperatorUP NormOperatorNormUP
  NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherDifferentialLocal
  NormHigherDifferentialGrouping NormHigherDifferentialFirst NormDifferentialUP
  NormLinearHigherVanishing NormJetUP NormJet NormJetSealed PolynomialFunctions FiniteNormEquivalence
  NormCompactFunctionBound NormDifferentialConvexBound InnerConvex.
From Menne2013 Require Import TaylorPolynomialTop.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth AreaIntegrandTaylorPolynomial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HessianLipschitz.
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
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).

(** Source for [mk2_7_6_modified_hessian_lipschitz]: MK2 7.6,
    the first paragraph of the proof. The quadratic exterior yields
    a compact support for the third differential. *)
Theorem mk2_7_6_modified_hessian_lipschitz (eta : R) (G : H -> R)
    (E : forall j, H -> Z j) :
  norm_class_all_orders hN hNS setT G ->
  (forall j x, DN G j x (E j x)) ->
  (forall x, 2*eta < N x -> G x = 1 + (N x)^+2 / 2) ->
  exists L : R, 0 < L /\ forall x y, ZN 2%N (E 2%N x - E 2%N y) <= L * N (x-y).
Proof.
move=> hG hE hOut.
have hPhi := @mk2_7_2_area_integrand_smooth R m.+1 n.
have [D hD] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT Phi hPhi.
have hD2 x := (hD 2%N).1 x I.
pose P := @NormJet.value R H R^o N NS hN hNS Z ev ZN hZ setT Phi 2%N 0 (D 2%N 0) (hD2 0).
have hJet := @NormJet.laws R H R^o N NS hN hNS Z ev ZN hZ setT Phi 2%N 0 (D 2%N 0) (hD2 0).
have hTop x : DN P 2%N x (D 2%N 0) :=
  @menne_taylor_polynomial_top R H N hN Phi 2%N 0 (D 2%N) P hD2 hJet x.
have hWhole x (_ : setT x) : norm_domain_interior N setT x.
  exists 1; split; first exact: ltr01.
  by move=> v hv.
have hP3 := @norm_higher_constant_field_step R H R^o N NS hN hNS
  Z ev ZN hZ setT hWhole P 2%N (D 2%N 0) (fun x _=> hTop x).
pose O x := 2*eta < N x.
have hOpen x (hx : O x) : norm_domain_interior N O x.
  exists (N x-2*eta); split; first by rewrite subr_gt0; exact: hx.
  move=> v hv; rewrite /O.
  have ht := real_seminorm_triangle hN.1 (x+v) (-v).
  rewrite addrK (real_seminorm_negate hN.1) in ht.
  have hv' : N v < N x-2*eta := hv.
  lra.
have hSame x (hx : O x) (_ : setT x) : (G x : R^o) = P x.
  rewrite (hOut x hx).
  exact: (esym (@area_taylor_second_polynomial R m n P hJet x)).
have hZero x (hx : O x) : E 3%N x = 0.
  have hLocal := @norm_higher_differential_local_agreement R H R^o N NS hN hNS
    Z ev ZN hZ 3%N setT setT O G P hOpen (fun _ _ => iff_refl _) hSame x hx 0.
  exact: (norm_higher_differential_unique hN hNS hZ (hE 3%N x) (hLocal.2 (hP3 x I))).
have [F hF] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT G hG.
have hFields x : F 3%N x = E 3%N x :=
  norm_higher_differential_unique hN hNS hZ ((hF 3%N).1 x I) (hE 3%N x).
have hCont := (hF 3%N).2.
have hFE : F 3%N = E 3%N by apply: funext.
rewrite hFE in hCont.
have hbasis := @hom_rank_one_baseP R (R_n R m.+1) (R_n R n) m.+1 n
    (@coordinate_basis R m.+1) (@coordinate_basisP R m.+1)
    (@coordinate_basis R n) (@coordinate_basisP R n).
have hK := @finite_norm_closed_ball_compact R H _ _ hbasis N hN 0 (2*eta).
pose hN3 := continuous_multilinear_norm_is_norm hNS (hZ 3%N).
have [L [hL hLocal]] := @norm_class_zero_compact_bounded R H (Z 3%N)
  N (ZN 3%N) hN hN3 setT [set x | N (x-0) <= 2*eta] (E 3%N) hK (fun _ _=>I) hCont.
have hBound x : ZN 3%N (E 3%N x) <= L.
  case: (leP (N x) (2*eta))=> hx.
  - apply: hLocal; by rewrite /= subr0.
  - by rewrite (hZero x hx) (real_seminorm_zero hN3.1); exact: ltW hL.
pose hN2 := continuous_multilinear_norm_is_norm hNS (hZ 2%N).
pose W j := @ContinuousMultilinear.space R j H (Z 2%N) N (ZN 2%N) hN hN2.
pose ew j := @ContinuousMultilinear.evaluation R j H (Z 2%N) N (ZN 2%N) hN hN2.
pose WN j := @ContinuousMultilinear.norm R j H (Z 2%N) N (ZN 2%N) hN hN2.
pose hW j := @ContinuousMultilinear.laws R j H (Z 2%N) N (ZN 2%N) hN hN2.
have [J [K [hJ [hJN [hJK hKJ]]]]] :=
  continuous_multilinear_grouping_family_exists hN hNS hZ hW.
have hRep x z : DN G 2%N x z -> E 2%N x = z :=
  norm_higher_differential_unique hN hNS hZ (hE 2%N x).
have hDom : (fun x=> exists z, DN G 2%N x z) = setT.
  apply/seteqP; split=> x _; first exact I.
  by exists (E 2%N x).
have hConvex : is_inner_convex (setT : set H) by move=> x y _ _ t ht.
have hDerivative x : exists Q : Hom H (Z 2%N),
    has_norm_differential N (ZN 2%N) setT (E 2%N) x Q /\
    forall v, ZN 2%N (Q v) <= L * N v.
  pose w := J 1%N (E 3%N x).
  have h := @norm_higher_differential_grouping R H R^o N NS hN Z ev ZN hZ
    2%N W ew WN J K hJ hJN hJK hKJ setT G (E 2%N) hRep 1%N x w.
  have hw := h.2 (ex_intro _ (E 3%N x) (conj (hE 3%N x) erefl)).
  rewrite hDom in hw.
  have hFirst := (@norm_higher_differential_first R H (Z 2%N) N (ZN 2%N) hN hN2
    W ew WN hW setT (E 2%N) x w).1 hw.
  exists (continuous_multilinear_one_operator (hW 1%N) w); split; first exact hFirst.
  move=> v.
  have hNorm := norm_operator_bound (continuous_multilinear_one_norm_laws (hW 1%N) w) v.
  have hWNorm : WN 1%N w = ZN 3%N (E 3%N x) := hJN 1%N (E 3%N x).
  have hWL : WN 1%N w <= L by rewrite hWNorm; exact: hBound x.
  exact: le_trans hNorm (ler_wpM2r (inner_norm_nonnegative hB v) hWL).
exists L; split; first exact hL.
move=> x y.
exact: (@norm_differential_convex_bound R H (Z 2%N) N (ZN 2%N) hN hN2
  setT setT (E 2%N) L hConvex (ltW hL) (fun a _ => hDerivative a) x y I I).
Qed.
End HessianLipschitz.
