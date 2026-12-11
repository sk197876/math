(** Federer (1969), 4.2.2, p. 398: the homotopy formula at a fixed
    radius.  For a current P with spt P in {u > 0}, flat with flat
    boundary, the homotopy formula of 4.1.14 (p. 372) on the open set
    {u > 0} gives
      g#P - f#P = d h#([0,1] x P) + h#([0,1] x dP)    (degree > 0),
      g#P - f#P = d h#([0,1] x P)                     (degree 0).
    Applied to P = T restricted to U_r, r > 0, with
    dP = (dT) restricted to U_r - <T,u,r+> (4.2.1, p. 395), this yields
      d h#([0,1] x (T restricted to U_r))
        = g#(T restricted to U_r) - f#(T restricted to U_r)
          - h#([0,1] x ((dT) restricted to U_r)) + h#([0,1] x <T,u,r+>).
    Finally, if |f| <= c and |g| <= c on spt T cap {u > 0}, then
      M h#([0,1] x <T,u,r+>) <= 2c r^(1-m) M<T,u,r+>,
    the estimate of Federer 4.2.2, p. 398, with xi <= 2c.  The degree of
    T is m = j + 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentFiniteMassRepresentation NormalCurrentsUP FlatCurrentsUP
  FlatCurrentBoundary IntegralCurrentInclusions CurrentMeasurableRestriction
  CurrentSlicesUP CurrentOpenRestriction CurrentOpenRestrictionBoundary
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzAffineChainSealed
  CurrentLipschitzAffineChainBasic CurrentLipschitzAffineHomotopyFormula
  MeasureIntegralBounds SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationSuperlevel
  AdmissibleDeformationSlice AdmissibleDeformationChainImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationHomotopyImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation D := (fun p => @current_space R h2 k FullY hFullY p).
Local Notation spt := (fun p (P : C p) =>
  @current_support R h2 n Full hFull p P).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation hWFull := (fun (x : X) (_ : W x) => I).
Variables f g : X -> Y.
Hypothesis hf : is_admissible_function u f.
Hypothesis hg : is_admissible_function u g.
Local Notation hFLocal := (@admissible_function_local R n k u f hf).
Local Notation hGLocal := (@admissible_function_local R n k u g hg).
Local Notation hFImage := (fun (x : X) (_ : W x) => (I : FullY (f x))).
Local Notation hGImage := (fun (x : X) (_ : W x) => (I : FullY (g x))).
Local Notation S := (fun p (P : C p) =>
  @current_open_restriction R h2 n p W Full hW hFull hWFull P).
Local Notation imagef := (@admissible_image R h2 n k u hu f hf).
Local Notation imageg := (@admissible_image R h2 n k u hu g hg).
Local Notation chain := (@admissible_chain_image R h2 n k u hu f g hf hg).

(** Source for [admissible_homotopy_cancel]: the group identity
    a + (b - c) - b + c = a, rearranging the homotopy formula in
    Federer 4.2.2, p. 398. *)
Let admissible_homotopy_cancel (V : zmodType) (a b c : V) :
  a + (b - c) - b + c = a.
Proof. by rewrite [b - c]addrC addrA addrK subrK. Qed.

(** Source for [admissible_chain_image_homotopy_succ]: for P of positive
    degree with spt P in {u > 0}, P and dP flat,
      g#P - f#P = d h#([0,1] x P) + h#([0,1] x dP),
    the homotopy formula of 4.1.14, p. 372, on {u > 0}; used in Federer
    4.2.2, p. 398. *)
Lemma admissible_chain_image_homotopy_succ p (P : C p.+1) :
  @is_flat_current R h2 n p.+1 Full hFull P ->
  @is_flat_current R h2 n p Full hFull
    (@current_boundary R h2 n p Full hFull P) ->
  spt p.+1 P `<=` W ->
  imageg P - imagef P =
    @current_boundary R h2 k p.+1 FullY hFullY (chain P) +
    chain (@current_boundary R h2 n p Full hFull P).
Proof.
move=> hP hBP hS.
have hSB : spt p (@current_boundary R h2 n p Full hFull P) `<=` W.
  by move=> x hx; apply: hS; exact: current_boundary_support_subset hx.
have hF := admissible_restriction_flat hu hP hS.
have hFB := admissible_restriction_flat hu hBP hSB.
rewrite (admissible_image_value hg hF) (admissible_image_value hf hF).
rewrite (admissible_chain_image_value hf hg hF).
rewrite (admissible_chain_image_value hf hg hFB).
rewrite (@current_lipschitz_affine_homotopy_positive_formula R h2 n k W FullY
  hW hFullY f g hFImage hGImage hFLocal hGLocal p (S p.+1 P) hF
  (fun _ _ _ _ => I)).
congr (_ + _).
move: hFB; rewrite (@current_open_restriction_boundary R h2 n p W Full hW
  hFull hWFull P)=> hFB.
exact: current_lipschitz_affine_chain_proof_independent.
Qed.

(** Source for [admissible_chain_image_homotopy_zero]: for P of degree
    zero with spt P in {u > 0}, P flat,
      g#P - f#P = d h#([0,1] x P),
    the homotopy formula of 4.1.14, p. 372, on {u > 0}; used in Federer
    4.2.2, p. 398. *)
Lemma admissible_chain_image_homotopy_zero (P : C 0%N) :
  @is_flat_current R h2 n 0%N Full hFull P -> spt 0%N P `<=` W ->
  imageg P - imagef P =
    @current_boundary R h2 k 0%N FullY hFullY (chain P).
Proof.
move=> hP hS.
have hF := admissible_restriction_flat hu hP hS.
rewrite (admissible_image_value hg hF) (admissible_image_value hf hF).
rewrite (admissible_chain_image_value hf hg hF).
exact: (@current_lipschitz_affine_homotopy_zero_formula R h2 n k W FullY
  hW hFullY f g hFImage hGImage hFLocal hGLocal (S 0%N P) hF
  (fun _ _ _ _ => I)).
Qed.

Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).

Section Positive.
Variable j : nat.
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Local Notation bd := (@current_boundary R h2 n j Full hFull).
Local Notation bdY := (@current_boundary R h2 k j.+1 FullY hFullY).
Variable T : C j.+1.
Hypothesis hT : is_admissible_degree_current u T.
Hypothesis hB : is_admissible_degree_current u (bd T).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n j.+1 Full hFull T hT.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
      T hT.1.1.1 r)).
Local Notation Br r :=
  (@current_measurable_restriction R h2 n j Full hFull (bd T) hB.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
      (bd T) hB.1.1.1 r)).
Local Notation slice r :=
  (@current_slice_plus R h2 n j Full hFull u hc T hT.1.1.1 hT.1.1.2 r).

(** Source for [admissible_superlevel_chain_homotopy]: for r > 0,
      d h#([0,1] x (T restricted to U_r))
        = g#(T restricted to U_r) - f#(T restricted to U_r)
          - h#([0,1] x ((dT) restricted to U_r)) + h#([0,1] x <T,u,r+>),
    from the homotopy formula of 4.1.14, p. 372, and
    d(T restricted to U_r) = (dT) restricted to U_r - <T,u,r+> (4.2.1,
    p. 395); Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_chain_homotopy r : 0 < r ->
  bdY (chain (Tr r)) =
    imageg (Tr r) - imagef (Tr r) - chain (Br r) + chain (slice r).
Proof.
move=> hr.
have [hTflat _] := admissible_restriction_flat_mass (hN:=hT.1)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j.+1
    T hT.1.1.1 r).
have hDflat : @is_flat_current R h2 n j Full hFull (bd (Tr r)).
  by case: hTflat=> K hK; exists K; exact: flat_current_boundary_supported.
have hS := @admissible_superlevel_domain R h2 n j.+1 u hu T hT.1 r hr.
rewrite (admissible_chain_image_homotopy_succ hTflat hDflat hS).
have hEq : bd (Tr r) = Br r - slice r.
  have hw : hB.1.1.1 = hT.1.1.2 := Prop_irrelevance _ _.
  rewrite /current_slice_plus hw.
  by rewrite opprB addrC subrK.
have [hBflat _] := admissible_restriction_flat_mass (hN:=hB.1)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
    (bd T) hB.1.1.1 r).
have hSB := @admissible_superlevel_domain R h2 n j u hu (bd T) hB.1 r hr.
have hSS := @admissible_slice_domain R h2 n j u hu T hT.1 r hr.
rewrite hEq (admissible_chain_image_sub hf hg).
- exact/esym/admissible_homotopy_cancel.
- exact: admissible_restriction_flat hBflat hSB.
- exact: admissible_restriction_flat (admissible_slice_flat hu hT.1 r) hSS.
Qed.

(** Source for [admissible_slice_chain_mass]: if |f| <= c and |g| <= c
    on spt T cap {u > 0}, r > 0 and M<T,u,r+> < oo, then
      M h#([0,1] x <T,u,r+>) <= ||<T,u,r+>||(|g - f| r^(1-m))
        <= 2c r^(1-m) M<T,u,r+>,
    because spt<T,u,r+> lies in {u = r} cap spt T (4.2.1, p. 395) and
    by the mass bound of 4.1.14, p. 372; Federer 4.2.2, p. 398, with
    the constant xi <= 2c. *)
Lemma admissible_slice_chain_mass (c : R) r :
  (forall x, W x -> spt j.+1 T x -> NY (f x) <= c /\ NY (g x) <= c) ->
  0 < r -> (M j (slice r) < +oo)%E ->
  (MY (1 + j)%N (chain (slice r)) <=
    ((c + c) * (r^-1) ^+ j)%:E * M j (slice r))%E.
Proof.
move=> hcBall hr hFin.
have hPr := current_finite_mass_representation hFin.
have hSS := @admissible_slice_domain R h2 n j u hu T hT.1 r hr.
apply: le_trans (@admissible_chain_image_mass_bound R h2 n k u hu f g hf hg j
  (slice r) hPr (admissible_slice_flat hu hT.1 r) hFin hSS) _.
apply: (@admissible_support_weight_bound R h2 n j (slice r) hPr
  (fun x => NY (g x - f x) * admissible_weight_power u j x))=> // x hx.
have [hxr hxT] := current_slice_plus_support_subset hx.
have hxW : W x by rewrite /W /= hxr.
have [hfc hgc] := hcBall x hxW hxT.
rewrite /admissible_weight_power hxr.
apply: ler_wpM2r; first by rewrite exprn_ge0 // invr_ge0 ltW.
apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
by rewrite (real_seminorm_negate hNY.1) lerD.
Qed.
End Positive.

Section Zero.
Local Notation bdY := (@current_boundary R h2 k 0%N FullY hFullY).
Variable T : C 0%N.
Hypothesis hT : is_admissible_degree_current u T.
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n 0%N Full hFull T hT.1.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc 0%N
      T hT.1.1.1 r)).

(** Source for [admissible_superlevel_chain_homotopy_zero]: for r > 0
    and T of degree zero,
      d h#([0,1] x (T restricted to U_r))
        = g#(T restricted to U_r) - f#(T restricted to U_r),
    by the homotopy formula of 4.1.14, p. 372; Federer 4.2.2, p. 398. *)
Lemma admissible_superlevel_chain_homotopy_zero r : 0 < r ->
  bdY (chain (Tr r)) = imageg (Tr r) - imagef (Tr r).
Proof.
move=> hr.
have [hTflat _] := admissible_restriction_flat_mass (hN:=hT.1)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc 0%N
    T hT.1.1.1 r).
have hS := @admissible_superlevel_domain R h2 n 0%N u hu T hT.1 r hr.
by rewrite (admissible_chain_image_homotopy_zero hTflat hS).
Qed.
End Zero.
End AdmissibleDeformationHomotopyImage.
