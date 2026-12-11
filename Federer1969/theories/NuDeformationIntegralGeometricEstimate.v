(** Federer (1969), 4.2.26, p. 431, (4.2.14)^nu. The modular
    counterpart of the 4.2.13 scale estimate implies the null
    variation theorem by the cycle proof of 4.2.14, p. 411. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentBoundary
  SmoothCompactSet IntegralCurrentClassesUP IntegralGeometricMeasure
  FlatChainsModNuSplit FlatChainsModNuSize FlatChainsModNuMass
  NuDeformationIntegralGeometricReduction NuDeformationIntegralGeometricCycle.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricScaledEstimate.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation gif d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation gifIn J d :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull d J).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation VV d := (@nu_variation R h2 n Full hFull nu d).
Local Notation Fnu J d := (@nu_flat_size R h2 n Full hFull J nu d).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Local Notation pre K := ([set x : UT | K (set_val x)]).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation IG d hmn := (@integral_geometric_measure R n d hmn 1%E).

(** Source for [nu_deformation_integral_geometric_scaled_claim]:
    the 4.2.13 estimate of modular flat size used at 4.2.26, p. 431.
    Here we only need eps at most one, a common compact index, and
    constants independent of both eps and the input current. *)
Definition nu_deformation_integral_geometric_scaled_claim j : Prop :=
  forall (hmn : (j.+1 < n)%N) (D : Index) (K : set XT),
    (0 < nu)%N -> compact K -> IG j.+1 (ltnW hmn) K = 0%E ->
    exists (J : Index) (a b : R), 0 <= a /\ 0 <= b /\
      smooth_compact_carrier D `<=` Int J /\
      forall S : C j.+1, gifIn D j.+1 S -> (Mnu j.+1 S < +oo)%E ->
        (Mnu j (bd j S) < +oo)%E -> forall eps : R, 0 < eps -> eps <= 1 ->
        (Fnu J j.+1 S <= a%:E * VV j.+1 S (~` pre K) +
          (eps * b)%:E * (Mnu j.+1 S + Mnu j (bd j S)))%E.

(** Source for [nu_deformation_integral_geometric_remove_scale]:
    the passage eps to zero in Federer 4.2.14, p. 411, with actual
    finite modular masses for 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_remove_scale
    (q a b : \bar R) (c : R) :
  (0 <= b < +oo)%E -> 0 <= c ->
  (forall eps : R, 0 < eps -> eps <= 1 -> (q <= a + (eps * c)%:E * b)%E) ->
  (q <= a)%E.
Proof.
move=> /andP [h0 hFin] hc hE.
have hEq : b = (fine b)%:E by rewrite fineK // ge0_fin_numE.
have hb : 0 <= fine b by exact: fine_ge0 _.
apply/lee_addgt0Pr=> e he.
pose d := c * fine b.
have hd : 0 <= d := mulr_ge0 hc hb.
have hd1 : 0 < d + 1 by lra.
pose eps := Num.min 1 (e / (d + 1)).
have hp : 0 < eps by rewrite /eps lt_min ltr01 divr_gt0.
have h1 : eps <= 1 by rewrite /eps ge_min lexx.
have hEd : eps * c * fine b <= e.
  rewrite -mulrA -/d.
  have hMin : eps <= e / (d + 1) by rewrite /eps ge_min lexx orbT.
  apply: le_trans (ler_wpM2r hd hMin) _.
  rewrite mulrAC ler_pdivrMr //; nra.
apply: le_trans (hE eps hp h1) _.
rewrite hEq -EFinM.
apply: leeD (lexx _) _.
by rewrite lee_fin.
Qed.

(** Source for [nu_deformation_integral_geometric_projection_of_scaled]:
    take eps to zero in the estimate of 4.2.13, p. 410, as in the
    cycle proof of Federer 4.2.14, p. 411. *)
Lemma nu_deformation_integral_geometric_projection_of_scaled j :
  nu_deformation_integral_geometric_scaled_claim j ->
  @nu_deformation_integral_geometric_projection_claim R h2 n nu j.
Proof.
move=> hScale hmn D K hNu hK hK0.
have [J [a [b [ha [hb [hDJ hE]]]]]] := hScale hmn D K hNu hK hK0.
exists J, a; split=> //; split=> // S hS hM hB.
apply: (nu_deformation_integral_geometric_remove_scale _ hb (hE S hS hM hB)).
apply/andP; split.
  by apply: adde_ge0; exact: nu_mass_ge0.
exact: lte_add_pinfty hM hB.
Qed.

(** Source for [nu_deformation_integral_geometric_null_from_estimate]:
    the modular form of Federer 4.2.14, stated in 4.2.26, p. 431,
    from the corresponding fixed-compact projection estimate. *)
Theorem nu_deformation_integral_geometric_null_from_estimate j
    (T : C j.+1) (hmn : (j.+1 <= n)%N) (A : set X) :
  nu_deformation_integral_geometric_scaled_claim j ->
  (0 < nu)%N -> gif j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  IG j.+1 hmn A = 0%E -> VV j.+1 T (pre A) = 0%E.
Proof.
move=> hScale.
apply: (@nu_deformation_integral_geometric_null_from_cycles
  R h2 n nu j T hmn A).
exact: (nu_deformation_integral_geometric_cycle_of_projection
  (nu_deformation_integral_geometric_projection_of_scaled hScale)).
Qed.
End NuGeometricScaledEstimate.
