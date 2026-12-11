(** Federer (1969), 4.2.25, pp. 420-421: the observation
      script-F_K(R) <= c N(R)^((m+1)/m),   c = 9 (2 n^(2m+2))^4,
    for R in I_(m,K)(R^n) with K convex and N(R) < 1.

    Printed proof, p. 421.  "In case m = 1 the hypothesis implies
    dR = 0, and 4.2.10 yields Y in I_(2,K)(R^n) with dY = R,
    M(Y) <= gamma^2 M(R)^2 ... .  In case m > 1 we apply 4.2.10 twice
    to choose X in I_(m,K)(R^n) with dX = dR, M(X) <= gamma^alpha
    M(dR)^alpha, Y in I_(m+1,K)(R^n) with dY = R - X, M(Y) <=
    gamma^beta M(R - X)^beta ... ."  The fillings of 4.2.10 need not
    lie in K; they are moved into K by the nearest point map of K
    (file IndecomposableCurrentRetraction.v).  The constant of 4.2.10
    for the cycle dR of dimension m - 1 is 2 n^(2m); with it the
    estimate holds for every m (for m = 2 and n >= 2 the printed
    estimate with gamma = 2 n^(2m+2) in all three terms does not; see
    IndecomposableCurrentArithmetic.v).  If K is empty, then R = 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySquared
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSliceFlatLength CurrentVariationSubadditive NormalCurrentsUP
  CurrentNormalMass CurrentSupportExtensionality
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentWitnesses IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  IntegralCurrentAlgebra IntegralCurrentNegate IntegralFlatSizeUP
  IntegralFlatSizeSealed IntegralFlatSizeComparison RealPower
  ExtendedPositivePower ExtendedPositivePowerOrder
  BoundaryRectifiabilityIsoperimetric IntegralIsoperimetricTheorem
  IndecomposableCurrentStatement IndecomposableCurrentNormalMass
  IndecomposableCurrentRetraction IndecomposableCurrentArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentObservation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation g d := (@isoperimetric_4_2_10_constant R n d).
Local Notation cst d := (@indecomposable_observation_constant R n d).

(** Source for [indecomposable_mass_real]: M(A) < oo for A in
    I_m(R^n), 4.1.24, pp. 380-381; M(A) is the real number fine M(A).
    Supporting 4.2.25, p. 421. *)
Lemma indecomposable_mass_real p (A : C p) :
  integral p A -> M p A = (fine (M p A))%:E.
Proof.
case: p A=> [|j] A [K hA].
  rewrite fineK // ge0_fin_numE; last exact: current_mass_nonnegative.
  exact: (@rectifiable_current_finite_mass R h2 n 0%N Full hFull K A hA).
rewrite fineK // ge0_fin_numE; last exact: current_mass_nonnegative.
exact: (@rectifiable_current_finite_mass R h2 n j.+1 Full hFull K A hA.1).
Qed.

(** Source for [indecomposable_normal_mass_split]: N(A) = M(A) + M(dA)
    in positive degree, 4.1.7, p. 358, for A in I_m(R^n), as real
    numbers. *)
Lemma indecomposable_normal_mass_split j (A : C j.+1) : integral j.+1 A ->
  nm j.+1 A = fine (M j.+1 A) + fine (M j (bd j A)).
Proof.
move=> hA; have hbA : integral j (bd j A).
  by case: hA=> K hK; exists K; exact: integral_current_boundary_supported.
rewrite /indecomposable_normal_mass.
change (fine (M j.+1 A + M j (bd j A))%E =
  fine (M j.+1 A) + fine (M j (bd j A))).
by rewrite (indecomposable_mass_real hA) (indecomposable_mass_real hbA).
Qed.

(** Source for [indecomposable_power_real]: x^p of a real x in the
    extended reals, 2.4.12, p. 86; supporting 4.2.25, p. 420. *)
Lemma indecomposable_power_real (x p : R) :
  extended_positive_power x%:E p = (real_power x p)%:E.
Proof. by []. Qed.

(** Source for [indecomposable_filling]: Federer 4.2.10, p. 408, in
    the form used on p. 421: for a cycle T in I_(j+1)(R^n) there is
    S in I_(j+2)(R^n) with dS = T and M(S) <= (gamma M(T))^((j+2)/(j+1)),
    gamma = 2 n^(2j+4). *)
Lemma indecomposable_filling j (T : C j.+1) :
  integral j.+1 T -> bd j T = 0 ->
  exists S : C j.+2, [/\ integral j.+2 S, bd j.+1 S = T &
    (M j.+2 S <= (real_power (g j.+1 * fine (M j.+1 T))
      (j.+2%:R / j.+1%:R))%:E)%E].
Proof.
move=> hT hB.
have [S [hS [hSB hM]]] := @federer_4_2_10 R h2 n j.+1 hFull T hT hB.
exists S; split=> //.
have hp : 0 < j.+1%:R / j.+2%:R :> R by apply: divr_gt0; rewrite ltr0n.
have hMS := @current_mass_nonnegative R h2 n j.+2 Full hFull S.
rewrite (indecomposable_mass_real hT) -EFinM in hM.
have hpi : 0 < (j.+1%:R / j.+2%:R)^-1 :> R by rewrite invr_gt0.
have h := extended_positive_power_monotone
  (extended_positive_power_nonnegative _ _) hM hpi.
rewrite extended_positive_power_root_cancel // in h.
by rewrite indecomposable_power_real invf_div in h.
Qed.

Section IndecomposableObservationConvex.
Variable K : Index.
Hypothesis hConvex : is_inner_convex (smooth_compact_carrier K).
Hypothesis hNe : smooth_compact_carrier K !=set0.
Local Notation push p T :=
  (@indecomposable_convex_push R h2 n K hConvex hNe p T).

(** Source for [indecomposable_convex_filling]: Federer 4.2.25,
    p. 421, "4.2.10 yields Y in I_(m+1,K)(R^n)": the filling of
    4.2.10 moved into the convex set K by the nearest point map P,
    with d(P_# S) = P_# dS = dS and M(P_# S) <= M(S) (4.1.14,
    p. 371). *)
Lemma indecomposable_convex_filling j (T : C j.+1) :
  Integral j.+1 K T -> bd j T = 0 ->
  exists Y : C j.+2, [/\ Integral j.+2 K Y, bd j.+1 Y = T &
    (M j.+2 Y <= (real_power (g j.+1 * fine (M j.+1 T))
      (j.+2%:R / j.+1%:R))%:E)%E].
Proof.
move=> hTK hB.
have hT := indecomposable_integral_supported hTK.
have [S [hS hSB hM]] := indecomposable_filling hT hB.
exists (push j.+2 S); split.
- exact: indecomposable_convex_push_integral.
- rewrite indecomposable_convex_push_boundary; last first.
    exact: indecomposable_integral_flat.
  by rewrite hSB indecomposable_convex_push_fixed.
- apply: le_trans hM.
  exact: indecomposable_convex_push_mass (integral_current_is_rectifiable hS).
Qed.

(** Source for [indecomposable_observation_one]: Federer 4.2.25,
    p. 421, case m = 1: "the hypothesis implies dR = 0, and 4.2.10
    yields Y in I_(2,K)(R^n) with dY = R, M(Y) <= gamma^2 M(R)^2, hence
    script-F_K(R) <= M(Y) <= c N(R)^2"; Federer's R is Q here. *)
Lemma indecomposable_observation_one (Q : C 1%N) (hQ : IFlat 1%N K Q) :
  Integral 1%N K Q -> nm 1%N Q < 1 ->
  Size 1%N K Q hQ <=
    cst 1%N *
    real_power (nm 1%N Q) (2%:R / 1%:R).
Proof.
move=> hQK hN1.
have hQ' := indecomposable_integral_supported hQK.
have hbQ := integral_current_boundary_supported hQK.
have eN := indecomposable_normal_mass_split hQ'.
have hMQ0 : 0 <= fine (M 1%N Q).
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hMb0 : 0 <= fine (M 0%N (bd 0%N Q)).
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hbQ0 : bd 0%N Q = 0.
  apply: (indecomposable_zero_degree_gap hbQ).
  have hbQ' := indecomposable_integral_supported hbQ.
  by rewrite (indecomposable_mass_real hbQ') lte_fin; lra.
have [Y [hYK hYB hYM]] := indecomposable_convex_filling hQK hbQ0.
have hLow := integral_flat_size_lower (IntegralFlatSize.laws R h2 n 1%N Full
  hFull K Q hQ) (@rectifiable_current_zero R h2 n 1%N Full hFull K) hYK.1.
have hY := indecomposable_integral_supported hYK.
have hle : Q = 0 + bd 1%N Y by rewrite add0r hYB.
have {}hLow := hLow hle.
rewrite (@current_mass_zero R h2 n 1%N Full hFull) add0e in hLow.
have hS := le_trans hLow hYM.
rewrite lee_fin in hS.
apply: le_trans hS _.
have hg0 := @indecomposable_constant_ge0 R n 1.
have hmon : real_power (g 1%N * fine (M 1%N Q)) (2%:R / 1%:R) <=
    real_power (g 1%N * nm 1%N Q) (2%:R / 1%:R).
  apply: real_power_monotone; first exact: mulr_ge0.
    by apply: ler_wpM2l=> //; lra.
  by rewrite divr1 ltr0n.
apply: le_trans hmon _.
apply: (@indecomposable_observation_arithmetic_one R n).
exact: indecomposable_normal_mass_ge0.
Qed.

(** Source for [indecomposable_observation_higher]: Federer 4.2.25,
    p. 421, case m = k + 2 > 1: "we apply 4.2.10 twice to choose
    X in I_(m,K)(R^n) with dX = dR, ... Y in I_(m+1,K)(R^n) with
    dY = R - X, ... script-F_K(R) <= M(X) + M(Y) <= ... <= c N(R)^beta",
    with the constant 2 n^(2m) of 4.2.10 for the (m-1)-cycle dR (see
    the file header); Federer's R is Q here. *)
Lemma indecomposable_observation_higher k (Q : C k.+2)
    (hQ : IFlat k.+2 K Q) :
  Integral k.+2 K Q -> nm k.+2 Q < 1 ->
  Size k.+2 K Q hQ <=
    cst k.+2 *
    real_power (nm k.+2 Q) (k.+3%:R / k.+2%:R).
Proof.
move=> hQK hN1.
have hQ' := indecomposable_integral_supported hQK.
have hbQK := integral_current_boundary_supported hQK.
have eN := indecomposable_normal_mass_split hQ'.
set a := fine (M k.+1 (bd k.+1 Q)) in eN.
set b := fine (M k.+2 Q) in eN.
have ha : 0 <= a by apply: fine_ge0; exact: current_mass_nonnegative.
have hb : 0 <= b by apply: fine_ge0; exact: current_mass_nonnegative.
have hbbQ : bd k (bd k.+1 Q) = 0 := current_boundary_squared Q.
have [Z [hZK hZB hZM]] := indecomposable_convex_filling hbQK hbbQ.
have hZ := indecomposable_integral_supported hZK.
have hDK : Integral k.+2 K (Q - Z).
  exact: integral_current_add_supported hQK
    (integral_current_negate_supported hZK).
have hD := indecomposable_integral_supported hDK.
have hL := hom_linear (@current_boundary R h2 n k.+1 Full hFull).
have hDB : bd k.+1 (Q - Z) = 0 by rewrite (linB hL) hZB subrr.
have [Y [hYK hYB hYM]] := indecomposable_convex_filling hDK hDB.
have hY := indecomposable_integral_supported hYK.
have hLow := integral_flat_size_lower (IntegralFlatSize.laws R h2 n k.+2 Full
  hFull K Q hQ) hZK.1 hYK.1.
have hsum : Q = Z + bd k.+2 Y by rewrite hYB addrC subrK.
have {}hLow := hLow hsum.
rewrite (indecomposable_mass_real hZ) (indecomposable_mass_real hY)
  -EFinD lee_fin in hLow.
rewrite (indecomposable_mass_real hZ) lee_fin -/a in hZM.
rewrite (indecomposable_mass_real hY) lee_fin in hYM.
have hsub := current_mass_subadditive Q (- Z).
rewrite current_mass_negate (indecomposable_mass_real hD)
  (indecomposable_mass_real hQ') (indecomposable_mass_real hZ) -EFinD
  lee_fin -/b in hsub.
set u := real_power (g k.+1 * a) (k.+2%:R / k.+1%:R) in hZM.
have hg10 := @indecomposable_constant_ge0 R n k.+1.
have hg20 := @indecomposable_constant_ge0 R n k.+2.
have hD0 : 0 <= fine (M k.+2 (Q - Z)).
  by apply: fine_ge0; exact: current_mass_nonnegative.
have hbeta : 0 < k.+3%:R / k.+2%:R :> R by apply: divr_gt0; rewrite ltr0n.
have hYu : fine (M k.+3 Y) <=
    real_power (g k.+2 * (b + u)) (k.+3%:R / k.+2%:R).
  apply: le_trans hYM _.
  apply: real_power_monotone=> //; first exact: mulr_ge0.
  by apply: ler_wpM2l=> //; lra.
have hab : a + b <= 1 by lra.
have hA := @indecomposable_observation_arithmetic R n k a b ha hb hab.
rewrite -/u in hA.
rewrite eN addrC.
rewrite /indecomposable_observation_constant.
lra.
Qed.
End IndecomposableObservationConvex.

(** Source for [federer_4_2_25_observation]: Federer 4.2.25, p. 420:
    "If R in I_(m,K)(R^n), K is convex and N(R) < 1, then
    script-F_K(R) <= c N(R)^((m+1)/m) where c = 9 (2 n^(2m+2))^4", for
    m = j + 1 and every compact convex K; the empty K is included. *)
Theorem federer_4_2_25_observation j :
  indecomposable_observation_statement h2 n j.
Proof.
move=> K hConvex Q hQK hN1 hQ.
have hQ' := indecomposable_integral_supported hQK.
rewrite (indecomposable_normal_mass_real hQ') lte_fin in hN1.
rewrite (indecomposable_normal_mass_real hQ') indecomposable_power_real.
rewrite -EFinM lee_fin.
case: (pselect (smooth_compact_carrier K !=set0))=> [hNe|hNe].
  case: j Q hQK hN1 hQ hQ'=> [|k] Q hQK hN1 hQ hQ'.
    exact (indecomposable_observation_one hConvex hNe hQ hQK hN1).
  exact (indecomposable_observation_higher hConvex hNe hQ hQK hN1).
have hQ0 : Q = 0.
  apply/current_empty_support_iff_zero=> x hx; apply: hNe; exists x.
  exact: (@rectifiable_current_support R h2 n j.+1 Full hFull K Q hQK.1).
subst Q.
rewrite (integral_flat_size_zero_current (IntegralFlatSize.laws R h2 n j.+1
  Full hFull K 0 hQ)).
apply: mulr_ge0; last exact: real_power_nonnegative.
rewrite /indecomposable_observation_constant; apply: mulr_ge0=> //.
exact: exprn_ge0 (@indecomposable_constant_ge0 R n j.+1).
Qed.
End IndecomposableCurrentObservation.
