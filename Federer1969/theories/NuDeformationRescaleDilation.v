(** Federer (1969), 4.2.9, p. 406, and 4.2.26, pp. 430–431.
    The actual dilation preserves congruence and scales the
    modular mass by the degree power of its scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentDilation FlatCurrentsUP
  IntegralCurrentClassesUP FlatBoxRigidityBox
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatSmoothPushforward CurrentFlatLipschitzPushforwardBasic
  IntegralIsoperimetricDilation DeformationTheoremDilation
  LipschitzUP LipschitzConstantSealed FlatChainsModNuCongruence
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuNormalMass
  FlatChainsModNuPushforward
  NuMassPushInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationRescaleDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation Flat d := (@is_flat_current R h2 n d Full hFull).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Cong d := (@nu_congruent R h2 n Full hFull nu d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Nnu d := (@nu_normal_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation D e := (@current_dilation_map R n e).
Local Notation hImage e := (@current_dilation_image R n e).
Local Notation hLocal e := (@flat_box_affine_local R n n (D e)
  (@isoperimetric_dilation_affine R n e)).
Local Notation Push d e := (@CurrentFlatLipschitzPushforward.value R h2
  n n d Full Full hFull hFull (D e) (hImage e) (hLocal e)).

Variable e : R.
Hypothesis he : 0 < e.
Local Notation Dil d T := (@current_dilation R h2 n d e he T).

(** Source for [dilation_flatE]: Federer 4.2.26, p. 431,
    the Lipschitz push agrees with the smooth dilation. *)
Local Lemma dilation_flatE d (T : C d) (hT : Flat d T) :
  Push d e T hT = Dil d T.
Proof.
exact: (@current_flat_lipschitz_pushforward_smooth R h2 n n d Full Full
  hFull hFull (D e) (hImage e) (hLocal e) T hT (current_dilation_smooth n e)
  (current_dilation_proper (T := T) he)).
Qed.

(** Source for [nu_deformation_dilation_integral_flat]:
    the dilation in 4.2.9, p. 406, uses the Lipschitz pushforward
    of integral flat currents in 4.2.26, p. 424. *)
Lemma nu_deformation_dilation_integral_flat d (T : C d) :
  IF d T -> IF d (Dil d T).
Proof.
move=> [K hK].
have hFlat : Flat d T := nu_flat_if_flat hK.
rewrite -(dilation_flatE hFlat).
exists (@current_lipschitz_compact_image R n n Full Full hFull
  (D e) (hImage e) (hLocal e) K).
exact: (@nu_flat_push_integral_flat R h2 n n Full Full hFull hFull
  (D e) (hImage e) (hLocal e) K d T hFlat hK).
Qed.

(** Source for [nu_deformation_dilation_congruent]:
    transport the zero modular flat size by the Lipschitz
    homomorphism of Federer 4.2.26, p. 424, using the dilation
    of 4.2.9, p. 406. *)
Lemma nu_deformation_dilation_congruent d (T S : C d) :
  Cong d T S -> Cong d (Dil d T) (Dil d S).
Proof.
move=> [K hZero].
have hFinite : (@nu_flat_size R h2 n Full hFull K nu d (T - S) < +oo)%E.
  by rewrite hZero ltey.
have hIF := @nu_flat_size_finite_integral_flat R h2 n Full hFull nu K d
  (T - S) hFinite.
have hFlat : Flat d (T - S) := nu_flat_if_flat hIF.
have hLip := @isoperimetric_dilation_lipschitz R n e
  (smooth_compact_carrier K) (ltW he).
pose XT := real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R n)).
have hLipschitz : @is_metric_lipschitz R XT XT (smooth_compact_carrier K) (D e).
  by exists e.
pose L := LipschitzConstant.value hLipschitz.
have hL := LipschitzConstant.laws hLipschitz.
have hBound := @federer_4_2_26_pushforward_bound R h2 n n Full Full
  hFull hFull (D e) (hImage e) (hLocal e) K nu d (T - S) hFlat L hIF hL.
have eSub : Dil d (T - S) = Dil d T - Dil d S.
  have eSum := deformation_dilation_add he (T - S) S.
  by rewrite subrK in eSum; rewrite eSum addrK.
rewrite dilation_flatE eSub hZero mule0 in hBound.
eexists; apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
exact hBound.
Qed.

(** Source for [nu_deformation_dilation_mass]:
    apply the two Lipschitz mass bounds of Federer 4.2.26,
    p. 430, to the dilation and its inverse from 4.2.9, p. 406. *)
Lemma nu_deformation_dilation_mass d (T : C d) :
  IF d T -> Mnu d (Dil d T) = ((e ^+ d)%:E * Mnu d T)%E.
Proof.
move=> hT.
have hFlat : Flat d T.
  by have [K hK] := hT; exact: nu_flat_if_flat hK.
have hInverse x : Full x -> D e^-1 (D e x) = x.
  move=> _; rewrite !current_dilation_mapE scalerA.
  by rewrite mulVf ?scale1r // lt0r_neq0.
have hLip := @isoperimetric_dilation_lipschitz R n e Full (ltW he).
have he' : 0 < e^-1 by rewrite invr_gt0.
have hLip' := @isoperimetric_dilation_lipschitz R n e^-1 Full (ltW he').
have [hUpper hLower] := @federer_4_2_26_mass_pushforward_comparison R h2 n n
  Full Full hFull hFull (D e) (D e^-1) (hImage e) (hImage e^-1)
  (hLocal e) (hLocal e^-1) nu d T hFlat e e^-1 hT hInverse hLip hLip'.
rewrite dilation_flatE in hUpper hLower.
have hPos : 0 < e ^+ d by rewrite exprn_gt0.
rewrite exprVn (lee_pdivlMl _ _ hPos) in hLower.
by apply/eqP; rewrite eq_le hUpper hLower.
Qed.

(** Source for [nu_deformation_dilation_mass_scaled]:
    divide by the degree power as in 4.2.9(2)–(3), p. 406,
    using the two mass bounds of 4.2.26, p. 430. *)
Lemma nu_deformation_dilation_mass_scaled d (T : C d) :
  IF d T -> (Mnu d (Dil d T) * ((e ^+ d)^-1)%:E = Mnu d T)%E.
Proof.
move=> hT; rewrite (nu_deformation_dilation_mass hT) muleC muleA -EFinM.
by rewrite mulVf ?mul1e // lt0r_neq0 // exprn_gt0.
Qed.

(** Source for [nu_deformation_dilation_normal_mass_finite]:
    finite modular normal mass, Federer 4.2.26, p. 429,
    is preserved for the application of the unit deformation. *)
Lemma nu_deformation_dilation_normal_mass_finite d (T : C d) :
  IF d T -> (Nnu d T < +oo)%E -> (Nnu d (Dil d T) < +oo)%E.
Proof.
case: d T => [|j] T hT hN.
  rewrite /= (nu_deformation_dilation_mass hT) expr0 mul1e.
  exact hN.
have hB := nu_global_boundary_integral_flat hT.
have h0T := @nu_mass_ge0 R h2 n Full hFull nu j.+1 T.
have h0B := @nu_mass_ge0 R h2 n Full hFull nu j (Bd j T).
change (is_true (Mnu j.+1 T + Mnu j (Bd j T) < +oo)%E) in hN.
have hMT := le_lt_trans (leeDl (Mnu j.+1 T) h0B) hN.
have hMB := le_lt_trans (leeDr (Mnu j (Bd j T)) h0T) hN.
rewrite /= (deformation_dilation_boundary he) !nu_deformation_dilation_mass //.
apply: lte_add_pinfty; apply: lte_mul_pinfty => //;
  by rewrite lee_fin exprn_ge0 ?ltW.
Qed.
End NuDeformationRescaleDilation.

Section NuDeformationRescaleInverse.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).

(** Source for [nu_deformation_dilation_mass_inverse]:
    the dilation inverse rescales the input masses by the
    factors in Federer 4.2.9(2)–(3), p. 406, and 4.2.26, p. 431. *)
Lemma nu_deformation_dilation_mass_inverse e (he' : 0 < e^-1) d
    (T : @current_space R h2 n Full hFull d) :
  @is_integral_flat_current R h2 n Full hFull d T ->
  (@nu_mass R h2 n Full hFull nu d (current_dilation he' T) =
    @nu_mass R h2 n Full hFull nu d T * ((e ^+ d)^-1)%:E)%E.
Proof.
by move=> hT; rewrite nu_deformation_dilation_mass // exprVn muleC.
Qed.
End NuDeformationRescaleInverse.
