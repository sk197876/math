(** Federer (1969), 4.2.19, pp. 415–417 for
    (4.2.20)^nu, p. 432. Use ordinary 4.2.20 on an
    integral approximation of the compact cut. This gives
    the near-identity map and small mass error needed
    before modular cubical deformation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentBoundary
  CurrentNormalMass
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion
  FlatCurrentsUP CurrentFiniteMassTriangle
  CurrentVariationSubadditive CurrentSliceFlatLength
  CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic RectifiableCurrentPushforward
  EuclideanClosedSupportTube IntegralApproximationStatement
  IntegralApproximationTheorem
  FlatChainsModNuSlice NormalTopCoefficient NuApproximationStatement
  NuApproximationCompactCut NuApproximationIntegralCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuApproximationMassPrimitive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation N := (@current_normal_mass R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation Poly := (@is_integral_polyhedral_current R h2 n m Full hFull).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation Var S hS := (@CurrentOpenAmbientVariation.value R h2 n m Full
  hFull S hS).
Local Notation Push f hf T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n n m Full Full hFull hFull f (fun _ _ => I) hf T hT).

(** Source for [nu_approximation_ordinary_flatten_mass]: the
    small-mass polyhedral approximation before the application
    of the deformation on p. 417, for the variant on p. 432.
    The avoided compact is null for the ordinary variation
    of the rectifiable lift. *)
Theorem nu_approximation_ordinary_flatten_mass (S : C) (hS : Rep S)
    (B : set XT) d rho :
  Rect S -> compact B -> Var S hS B = 0%E -> 0 < d -> 0 < rho ->
  exists (P : C) (f g : X -> X), Poly P /\ spt P `<=` tube (spt S) d /\
    @nu_approximation_near_identity R n (spt S) d f g /\
    (forall x, B x -> f x = x) /\
    forall hf hSF, (M (P - Push f hf S hSF) < rho%:E)%E.
Proof.
move=> hR hB hZero hd hRho.
pose c := (1 + d) ^+ m.
have hC : 0 < c.
  rewrite /c; apply: exprn_gt0.
  exact: addr_gt0 ltr01 hd.
pose e := rho / (4 * c).
have he : 0 < e by rewrite /e divr_gt0 // mulr_gt0 // ltr0n.
have [Y [U [hY [hYS [hDis [hUR [hUY hMU]]]]]]] :=
  @nu_approximation_compact_cut R h2 n m S hS B e hR hB hZero he.
have [L [t [hLI [hLS [ht [hLB hML]]]]]] :=
  @nu_approximation_integral_cut R h2 n m hFull Y B U d e
    hY hB hDis hUY hUR hd he.
pose u := Num.min (Num.min (d/2) t) (rho/4).
have hu : 0 < u by rewrite /u !lt_min !divr_gt0 ?ltr0n ?hd ?ht ?hRho.
have hud : u <= d/2 by rewrite /u !ge_min lexx.
have hut : u <= t by rewrite /u !ge_min lexx !orbT.
have hur : u <= rho/4 by rewrite /u !ge_min lexx orbT.
have hud' : u <= d by clear -hud hd; lra.
have [P [f [g hD]]] := @federer_4_2_20 R h2 n m hFull L u hLI hu.
have hfF x y : NX (f x - f y) <= (1+d) * NX (x-y).
  apply: le_trans (integral_approximation_lipschitz hD x y) _.
  apply: ler_wpM2r.
    exact: real_seminorm_nonnegative hNX.1 _.
  by rewrite lerD2l.
have hgF x y : NX (g x - g y) <= (1+d) * NX (x-y).
  apply: le_trans (integral_approximation_inverse_lipschitz hD x y) _.
  apply: ler_wpM2r.
    exact: real_seminorm_nonnegative hNX.1 _.
  by rewrite lerD2l.
have hLS' : spt L `<=` tube (spt S) (d/2).
  move=> x hx.
  exact: (@euclidean_closed_support_tube_mono R n Y (spt S) (d/2) (d/2)
    hYS (lexx _) x (hLS x hx)).
have hPS : spt P `<=` tube (spt S) d.
  move=> x hx.
  have hP0 := integral_approximation_support hD hx.
  apply: (@euclidean_closed_support_tube_mono R n (spt S) (spt S) (d/2+u) d
    (fun _ hx => hx) _ x).
    by clear -hud; lra.
  apply: (@euclidean_closed_support_tube_nested R n (spt S) (d/2) u x).
  exact: (@euclidean_closed_support_tube_mono R n (spt L) _ u u hLS' (lexx _)
  x hP0).
exists P, f, g; split; first exact: integral_approximation_polyhedral hD.
split; first exact hPS.
split.
  constructor; [exact: integral_approximation_diffeomorphism hD | exact hfF |
  exact hgF | |].
  - move=> x; exact: le_trans (integral_approximation_displacement hD x) hud'.
  - move=> x hx; apply: (@integral_approximation_far R h2 n hFull m u L P f g
  hD x) => a ha.
    have htube : d/2 + u <= d by clear -hud; lra.
    exact: (@integral_approximation_tube_far R n (spt S) x (d/2) u d
      htube hx a (hLS' a ha)).
split.
  move=> x hx; apply: (@integral_approximation_far R h2 n hFull m u L P f g
  hD x) => a ha.
  exact: le_trans hut (hLB x a hx ha).
move=> hf hSF.
have hLF := (rectifiable_current_is_flat_finite_mass
  (integral_current_is_rectifiable hLI)).1.
have hSR := @nu_flat_global_rect_sub R h2 n Full hFull m S L hR
  (integral_current_is_rectifiable hLI).
have [hSLF hSLFinite] := rectifiable_current_is_flat_finite_mass hSR.
have hSLM : (M (S - L) < (e+e)%:E)%E.
  have -> : S - L = (S - U) + (U - L) by rewrite addrA subrK.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  by rewrite EFinD; exact: lteD hMU hML.
have hL0 : 0 <= 1+d := ltW (addr_gt0 ltr01 hd).
have hPush := @integral_approximation_push_mass R h2 n hFull m f hf
  (S - L) hSLF (1+d) hL0 hfF hSLFinite.
rewrite (@current_flat_lipschitz_pushforward_subtract R h2 n n m Full Full
  hFull hFull f (fun _ _ => I) hf S L hSF hLF hSLF) in hPush.
have hPushSmall :
    (M (Push f hf S hSF - Push f hf L hLF) <= c%:E * (e+e)%:E)%E.
  apply: le_trans hPush _.
  apply: lee_wpmul2l (ltW hSLM).
  by rewrite lee_fin ltW.
have hPhi := @integral_approximation_normal_mass R h2 n hFull m u L P f g hD
  (fun _ _ => I) hf hLF.
have hMPL : (M (P - Push f hf L hLF) <= u%:E)%E.
  apply: le_trans _ hPhi.
  suff hMN k (Z : @current_space R h2 n Full hFull k) :
      (@CurrentMass.value R h2 n k Full hFull Z <=
        @current_normal_mass R h2 n Full hFull k Z)%E by exact: hMN.
  case: k Z=> [|j] Z //=.
  exact: leeDl _ (@current_mass_nonnegative R h2 n j Full hFull
    (@current_boundary R h2 n j Full hFull Z)).
have eP : P - Push f hf S hSF =
    (P - Push f hf L hLF) + -(Push f hf S hSF - Push f hf L hLF).
  by rewrite opprB addrA subrK.
rewrite eP; apply: le_lt_trans (current_mass_subadditive _ _) _.
rewrite current_mass_negate.
apply: le_lt_trans (leeD hMPL hPushSmall) _.
change (is_true ((u%:E + c%:E * (e+e)%:E) < rho%:E)%E).
rewrite -EFinM -EFinD lte_fin /e.
have h1 : c * (rho / (4 * c)) = rho / 4.
  by field; exact: lt0r_neq0 hC.
rewrite mulrDr h1; clear -hur hRho; lra.
Qed.
End NuApproximationMassPrimitive.
