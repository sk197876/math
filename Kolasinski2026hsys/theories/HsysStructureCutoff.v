(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure), second paragraph: "Choose
    ζ ∈ D(U, R) with ζ(x) = 1 for |x| <= ρ, and let f : R^n -> R^{n+1} be
    the map that equals ζu on U and 0 on R^n ∖ U. Then
    f ∈ W^{1,n}(R^n, R^{n+1}), f(x) = u(x) for x ∈ U(0, ρ), and
    Df(x) = Du(x) for L^n almost all x ∈ U(0, ρ)."

    The function ζ is the smooth radial cut-off of Federer 3.1.23,
    pp. 236–237 ([AnnularCutoff], [scaled_annular_cutoff_exists]), equal
    to 1 on B(0, ρ) and to 0 off U(0, s) with s = (1 + ρ)/2; ζu is in
    W^{1,n}(R^n, R^{n+1}) with weak differential ζ Du + Dζ · u on U and 0
    off U by Gilbarg and Trudinger (2001), (7.18), p. 150, and §7.5,
    p. 153 ([gt_7_5_vector_cutoff_zero_extension]). Since ζ = 1 on the
    open ball U(0, ρ), Dζ = 0 there (Federer 3.1.1, p. 209), and
    Df(x) = Du(x) holds at every x ∈ U(0, ρ). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates LinearBasis InnerNorm InnerMetric
  HilbertFormCompactness FiniteNormEquivalence EuclideanLebesgueDimensions
  EuclideanLebesgueCompactInner EuclideanClosedBallCompact MetricClosedBalls
  RadonMeasureUP MeasureUP MeasureBasic MeasureRestriction NormDifferentialUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormOpenDomainLaws NormClassOneUP NormRegularity NormRegularityOperations
  AnnularCutoffUP AnnularCutoffSealed ScaledCutoffUP AnnularCutoffScaling.
From GT2001 Require Import SobolevVectorMaps PotentialMorreyMollification
  SobolevCutoffZeroExtension.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StructureCutoff.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation heX := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation U := (hsys_ball 0 1).
Local Notation hU := (@gt_ball_norm_domain_interior R n 0 1).

(** Source for [hsys_whole_interior]: R^n is an open subset of itself,
    Federer 3.1.1, p. 209 ([norm_full_domain_interior]); the domain
    hypothesis of W^{1,p}(R^n) in Gilbarg and Trudinger (2001), §7.5. *)
Definition hsys_whole_interior (x : XT) (_ : setT x) :
    norm_domain_interior NX setT x :=
  norm_full_domain_interior NX x.

(** Source for [hsys_ball_finite_mass]: Kolasiński (2026), 3.10, proof:
    U = U(0, 1) has finite Lebesgue measure, since U ⊆ B(0, 1), which is
    compact (Federer 2.2.3, p. 62), and L^n is a Radon measure (Federer
    2.7.16(1), p. 134). *)
Lemma hsys_ball_finite_mass :
  exists mass : R, 0 <= mass /\
    measure_restrict Leb (U : set T) setT = mass%:E.
Proof.
have hLm := euclidean_lebesgue_is_measure R n.
have hK := @euclidean_closed_metric_ball_compact R n (0 : T) 1.
have hfin := radon_compact_finite (euclidean_lebesgue_radon R n) hK.
have hsub : (U : set T) `&` setT `<=` metric_closed_ball (0 : T) 1.
  move=> x [hx _]; rewrite /metric_closed_ball /= metric_sym.
  rewrite inner_metric_distanceE; exact: ltW hx.
have h0 := measure_nonnegative hLm ((U : set T) `&` setT).
have hle := measure_mono hLm hsub.
have hf : Leb ((U : set T) `&` setT) \is a fin_num.
  by rewrite ge0_fin_numE // (le_lt_trans hle hfin).
exists (fine (Leb ((U : set T) `&` setT))); split.
  by rewrite fine_ge0.
by rewrite /measure_restrict fineK.
Qed.

(** Source for [hsys_cutoff_differential_zero]: Federer 3.1.1, p. 209:
    if ζ has the differential L at a point x of the open ball
    U(0, ρ) ⊆ A, and ζ = 1 on U(0, ρ), then L = 0, since the restriction
    to U(0, ρ) agrees with the constant function 1, whose differential
    is 0 ([norm_differential_restrict], [norm_differential_unique]). *)
Lemma hsys_cutoff_differential_zero (A : X -> Prop) (zeta : X -> R^o)
    (rho : R) (x : X) (L : Hom X R^o) :
  (forall y, hsys_ball 0 rho y -> A y) ->
  (forall y, hsys_ball 0 rho y -> zeta y = 1) -> hsys_ball 0 rho x ->
  has_norm_differential NX NS A zeta x L -> L = 0.
Proof.
move=> hBA hz hx hL.
have hint : norm_domain_interior NX (fun y => NX (y - 0) < rho) x.
  exact: (@norm_open_ball_domain_interior R X NX GX 0 rho x hx).
have hLB := norm_differential_restrict hBA hint hL.
have hLc := @norm_differential_domain_agreement R X R^o NX NS GX
  (fun y => NX (y - 0) < rho) zeta (fun _ => 1) x L hz hLB.
have h0 := @norm_differential_constant R X R^o NX NS GX GS
  (fun y => NX (y - 0) < rho) x 1 hint.
rewrite (norm_differential_unique GX GS hLc h0).
by apply: hom_ext => v; rewrite !hom_zeroE.
Qed.

(** Source for [hsys_structure_cutoff]: Kolasiński (2026), proof of 3.10,
    second paragraph: for u ∈ W^{1,n}(U, R^{n+1}) and 0 < ρ < 1 there
    are ζ ∈ D(U, R) with ζ = 1 on B(0, ρ) and the map f = ζu (which
    vanishes on R^n ∖ U), with f ∈ W^{1,n}(R^n, R^{n+1}), f(x) = u(x) and
    Df(x) = Du(x) for x ∈ U(0, ρ). Here W^{1,n}(R^n, R^{n+1}) is
    [is_vector_sobolev_map] on the domain R^n, as in Hajłasz (2000),
    Theorem 12, p. 237. *)
Theorem hsys_structure_cutoff (u : X -> Z) (Du : X -> Hom X Z) (rho : R) :
  (1 < n)%N -> is_vector_sobolev_map hU n%:R u Du -> 0 < rho < 1 ->
  exists (f : X -> Z) (Df : X -> Hom X Z),
    is_vector_sobolev_map hsys_whole_interior n%:R f Df /\
    (forall x, ~ U x -> f x = 0) /\
    forall x, hsys_ball 0 rho x -> f x = u x /\ Df x = Du x.
Proof.
move=> hn hu /andP[hr0 hr1].
pose s := (rho + 1) / 2.
have hs0 : 0 < s by rewrite divr_gt0 // addr_gt0.
have hrs : rho < s by rewrite /s; lra.
have hs1 : s < 1 by rewrite /s; lra.
pose t := rho / s.
have ht : 0 < t < 1.
  by rewrite divr_gt0 //= ltr_pdivrMr // mul1r.
have hw0 := @AnnularCutoff.laws R X _ hX n _ heX t ht.
have [zeta hz] := @scaled_annular_cutoff_exists R X NX GX t _ _ 0 s hw0 hs0.
have hts : t * s = rho by rewrite /t divfK // gt_eqF.
have hz1 x : hsys_ball 0 rho x -> zeta x = 1.
  move=> hx; apply: (scaled_cutoff_inner hz); rewrite hts; exact: ltW hx.
pose K := [set y : XT | NX (y - 0) <= s].
have hK : compact K.
  exact: (@finite_norm_closed_ball_compact R X n ex heX NX GX 0 s).
have hKU : K `<=` (U : set XT).
  by move=> y hy; rewrite /hsys_ball /=; apply: le_lt_trans hy hs1.
have hzK x : ~ K x -> zeta x = 0.
  move=> hx; apply: (scaled_cutoff_outer hz).
  by rewrite leNgt; apply/negP => h; apply: hx; rewrite /K /= ltW.
have hZ : norm_class_all_orders GX GS U zeta.
  move=> k; apply: (norm_class_open_restriction _ _
    (scaled_cutoff_smooth hz k)) => // x hx.
  exact: hU hx.
have [Dz hDz] := (norm_class_firstP GX GS U zeta).1 (hZ 1%N).
have [mass [hm0 hm]] := hsys_ball_finite_mass.
have hp : 1 < (n%:R : R) by rewrite ltr1n.
have [DPsi [hIn hOut]] := @gt_7_5_cutoff_zero_extension_differential R n U
  zeta Dz n.+1 u Du.
have hf := @gt_7_5_vector_cutoff_zero_extension R n U hU hsys_whole_interior
  n%:R mass hp hm0 hm zeta Dz K hK hKU hZ hDz hzK n.+1 u Du DPsi hu hIn hOut.
exists (fun x => zeta x *: u x), DPsi; split; first exact: hf.
split.
  move=> x hx; rewrite hzK ?scale0r // => hKx; exact: hx (hKU x hKx).
move=> x hx; have hxU : U x.
  by rewrite /hsys_ball /=; apply: lt_trans hx hr1.
split; first by rewrite hz1 // scale1r.
have hD0 : Dz x = 0.
  apply: (hsys_cutoff_differential_zero (A := U) _ hz1 hx).
    by move=> y hy; rewrite /hsys_ball /=; apply: lt_trans hy hr1.
  exact: norm_class_one_differential hDz x hxU.
apply: hom_ext => v.
apply: (basis_linear_ext heX (hom_as_linear (DPsi x))
  (hom_as_linear (Du x))) => i.
apply/ffunP => j; rewrite (hIn x i j hxU) hD0 hom_zeroE mul0r addr0.
by rewrite hz1 // mul1r.
Qed.

End StructureCutoff.
