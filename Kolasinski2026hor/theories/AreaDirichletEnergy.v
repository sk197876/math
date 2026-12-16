(** MK2, Lemma 7.6. The area modification from Lemma 7.4
    supplies the normalized quadratic energy bounds needed for
    minimisation on the original Dirichlet class. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity NormSmoothFields
  NormDifferentialUP NormDifferentialDirectional NormHigherDifferentialUP NormHigherDifferentialUnique
  NormHigherDifferentialFirst NormMetric NormMetricScaleContinuity BorelFunctionUP BorelFunctionBasic
  ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed.
From Menne2013 Require Import HessianSlotDifferential.
From MK2 Require Import AreaIntegrand AreaIntegrandOrigin AreaIntegrandModification
  AreaIntegrandHessianLipschitz ConvexTaylorEnergy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ModifiedAreaEnergy.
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

Local Notation DG E x := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N x)).

(** Source for [mk2_7_6_normalized_area_data]: the choice of G
    in the first part of the proof of MK2 7.6, together with the
    normalization needed by the direct method. *)
Theorem mk2_7_6_normalized_area_data (epsilon : R) :
  0 < epsilon <= 1 ->
  exists (eta : R) (G : H -> R) (D E : forall j, H -> Z j),
    0 < eta <= 1 /\
    norm_class_all_orders hN hNS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, N x <= eta -> D j x=E j x) /\
    (forall x u, (1-epsilon)*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
      <= (1+epsilon)*(N u)^+2) /\
    (exists L : R, 0 < L /\ forall x y, ZN 2%N (E 2%N x-E 2%N y) <= L*N (x-y)) /\
    G 0 = 1 /\ DG E 0 = 0 /\
    (forall x, (1-epsilon)*(N x)^+2/2 <= G x-G 0 <= (1+epsilon)*(N x)^+2/2) /\
    norm_class_zero N (ZN 2%N) setT (E 2%N) /\
    (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) /\
    (forall x w, `|DG E x w| <= (1+epsilon)*N x*N w) /\
    forall w, is_borel_function (fun x : real_norm_metric_space hN =>
      (DG E x w : real_norm_metric_space hNS)).
Proof.
move=> he.
have [eta [G [D [E hData]]]] :=
  @mk2_7_4_area_integrand_modification R m n epsilon he.
move: hData=> [hEta [hG [hFields [hSame [hClose [hOutside [hEl hNorm]]]]]]].
have hIn0 : N 0 <= eta by rewrite inner_norm0; exact: ltW (andP hEta).1.
have [hPhi0 [hPhiD _]] := @mk2_7_3_area_origin_differentials R m n.
have hG0 : G 0 = 1.
  by rewrite -((hFields 0%N 0).2).2 -(hSame 0%N 0 hIn0) ((hFields 0%N 0).1).2 hPhi0.
have hE j x := (hFields j x).2.
have hD j x := (hFields j x).1.
have hFirst := (@norm_higher_differential_first R H R^o N NS hN hNS
  Z ev ZN hZ setT Phi 0 (D 1%N 0)).1 (hD 1%N 0).
have hDG0 : DG E 0 = 0.
  rewrite -(hSame 1%N 0 hIn0).
  exact: (norm_differential_unique hN hNS hFirst hPhiD).
have hUpper x u : ev 2%N [ffun _ : 'I_2 => u] (E 2%N x) <= (1+epsilon)*(N u)^+2.
  have h := multilinear_operator_bound (continuous_multilinear_norm_laws (hZ 2%N) (E 2%N x))
    [ffun _ : 'I_2 => u].
  have eprod : (\prod_(i < 2) N ([ffun _ : 'I_2 => u] i)) = (N u)^+2.
    under eq_bigr do rewrite ffunE.
    by rewrite prodr_const card_ord.
  rewrite eprod in h.
  apply: le_trans (ler_norm _) (le_trans h _).
  exact: (@ler_wpM2r R _ (sqr_ge0 _) _ _ (hNorm x)).
have hBoth x u : (1-epsilon)*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
    <= (1+epsilon)*(N u)^+2.
  by apply/andP; split; [exact: hEl x u|exact: hUpper x u].
have hLip := @mk2_7_6_modified_hessian_lipschitz R m n eta G E hG hE hOutside.
have [A hA] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT G hG.
have eA : A 2%N = E 2%N.
  apply: funext=> x.
  exact: (norm_higher_differential_unique hN hNS hZ ((hA 2%N).1 x I) (hE 2%N x)).
have hCont := (hA 2%N).2.
rewrite eA in hCont.
exists eta,G,D,E; split; first exact hEta.
split; first exact hG.
split; first exact hFields.
split; first exact hSame.
split; first exact hBoth.
split; first exact hLip.
split; first exact hG0.
split; first exact hDG0.
split.
- move=> x.
  have h := @mk2_7_6_energy_tangent_bounds R H N hN G E (1-epsilon) (1+epsilon)
    hE hCont hBoth 0 x.
  change (is_true ((1-epsilon)*(N x)^+2/2 <= G (0+x)-G 0-DG E 0 x
    <= (1+epsilon)*(N x)^+2/2)) in h.
  by rewrite add0r hDG0 hom_zeroE subr0 in h.
split; first exact hCont.
split; first exact hClose.
have hC : 0 <= 1+epsilon := addr_ge0 ler01 (ltW (andP he).1).
have hSlots := @menne_3_6_hessian_slot_lipschitz R H N hN G E hE (1+epsilon) hC hNorm.
split.
- move=> x w; have h := hSlots w x 0.
  by rewrite hDG0 hom_zeroE !subr0 mulrAC in h.
move=> w; apply: continuous_borel_function.
have hCw : 0 <= (1+epsilon)*N w := mulr_ge0 hC (inner_norm_nonnegative hB w).
apply: (@metric_fixed_lipschitz_continuous R (real_norm_metric_space hN)
  (real_norm_metric_space hNS) _ _ hCw)=> x y.
rewrite !real_norm_metric_distanceE.
exact: hSlots.
Qed.
Theorem mk2_7_6_normalized_area_energy (epsilon : R) :
  0 < epsilon <= 1 ->
  exists (eta : R) (G : H -> R) (D E : forall j, H -> Z j),
    0 < eta <= 1 /\
    norm_class_all_orders hN hNS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, N x <= eta -> D j x=E j x) /\
    (forall x u, (1-epsilon)*(N u)^+2 <= ev 2%N [ffun _ : 'I_2 => u] (E 2%N x)
      <= (1+epsilon)*(N u)^+2) /\
    (exists L : R, 0 < L /\ forall x y, ZN 2%N (E 2%N x-E 2%N y) <= L*N (x-y)) /\
    G 0 = 1 /\ DG E 0 = 0 /\
    forall x, (1-epsilon)*(N x)^+2/2 <= G x-G 0 <= (1+epsilon)*(N x)^+2/2.
Proof.
move=> he.
have [eta [G [D [E [hEta [hG [hD [hE [hEll [hLip [hG0 [hDG0 [hTaylor _]]]]]]]]]]]]] :=
  mk2_7_6_normalized_area_data he.
by exists eta,G,D,E.
Qed.
End ModifiedAreaEnergy.
