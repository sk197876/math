(** Federer (1969), 4.2.2, p. 398: the first step of the proof that
    H_u(f,g)T = H_v(f,g)T when f, g and T are both u and v admissible.
    If {w > 0} is contained in {u > 0} and f, g are u and w admissible,
    then the chains h#([0,1] x P) computed from the open sets {u > 0}
    and {w > 0} agree for every flat P with spt P in {w > 0}.  This is
    the neighbourhood independence of the affine chain of 4.1.14,
    pp. 371-372: the chain is computed on every open neighbourhood of
    the support of the source, here on {w > 0}, and the open
    restrictions of P to {u > 0} and to {w > 0} agree on {w > 0}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws CurrentDomain
  CurrentSpaces FlatCurrentsUP CurrentOpenRestriction
  CurrentOpenRestrictionSupport CurrentOpenRestrictionTransitive
  CurrentOpenRestrictionIdentity CurrentHomotopyUP CurrentHomotopyDomain
  CurrentCartesianDomain CurrentAffineHomotopySealed
  CurrentLipschitzAffineChainUP CurrentLipschitzAffineChainSealed
  CurrentAffineNeighbourhoodProductFlat CurrentAffineChainFullTargetLinear
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzProofIndependence
  AdmissibleDeformationUP AdmissibleDeformationImageMass
  AdmissibleDeformationImage AdmissibleDeformationChainImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [admissible_chain_time_interval]: all real times form an
    open parameter interval containing [0,1], Federer 4.1.9, p. 363,
    used for the affine chain of 4.1.14, p. 372, in 4.2.2, p. 398. *)
Lemma admissible_chain_time_interval (R : realType) :
  is_homotopy_parameter_interval (fun _ : R => True).
Proof.
by constructor; [exact: openT|move=> s t u hs ht hBetween|exact: I|exact: I].
Qed.

Section AdmissibleDeformationChainNestedDomain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variables U W : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hWU : forall x, W x -> U x.
Variables f g : X -> Y.
Hypothesis hFU : @is_locally_metric_lipschitz R XT YT U f.
Hypothesis hGU : @is_locally_metric_lipschitz R XT YT U g.
Hypothesis hFW : @is_locally_metric_lipschitz R XT YT W f.
Hypothesis hGW : @is_locally_metric_lipschitz R XT YT W g.
Variable Z : @current_space R h2 n U hU p.
Hypothesis hZ : @is_flat_current R h2 n p U hU Z.
Hypothesis hS : @current_support R h2 n U hU p Z `<=` W.
Local Notation Z' := (@current_open_restriction R h2 n p W U hW hU hWU Z).
Hypothesis hZ' : @is_flat_current R h2 n p W hW Z'.

(** Source for [admissible_chain_nested_domain]: if W is an open subset
    of U containing spt Z, the affine chain h#([0,1] x Z) computed on U
    equals the one computed on W from the restriction of Z to W, by the
    neighbourhood law of 4.1.14, pp. 371-372, applied on W to both
    chains; used in Federer 4.2.2, p. 398. *)
Lemma admissible_chain_nested_domain :
  CurrentLipschitzAffineChain.value R h2 n k p U FullY hU hFullY f g hFU hGU
    Z hZ (fun _ _ _ _ => I) =
  CurrentLipschitzAffineChain.value R h2 n k p W FullY hW hFullY f g hFW hGW
    Z' hZ' (fun _ _ _ _ => I).
Proof.
have hA := admissible_chain_time_interval R.
have hS' : @current_support R h2 n W hW p Z' `<=` W.
  by move=> x; rewrite (@current_open_restriction_support R h2 n p W U hW hU
    hWU Z); case.
have hWW : forall x, W x -> W x by [].
have hP1 := @current_affine_neighbourhood_product_flat R h2 n p
  (fun _ : R => True) hA U W hU hW hWU Z hZ hS.
have hP2 := @current_affine_neighbourhood_product_flat R h2 n p
  (fun _ : R => True) hA W W hW hW hWW Z' hZ' hS'.
rewrite ((CurrentLipschitzAffineChain.laws R h2 n k p U FullY hU hFullY f g
  hFU hGU Z hZ (fun _ _ _ _ => I)).2 (fun _ : R => True) hA W hW hWU hS
  (fun _ _ _ _ => I) hP1).
rewrite ((CurrentLipschitzAffineChain.laws R h2 n k p W FullY hW hFullY f g
  hFW hGW Z' hZ' (fun _ _ _ _ => I)).2 (fun _ : R => True) hA W hW hWW hS'
  (fun _ _ _ _ => I) hP2).
rewrite /current_affine_neighbourhood_pushforward.
move: hP1 hP2; rewrite /current_affine_neighbourhood_product.
rewrite (@current_open_restriction_identity R h2 n p W hW hWW Z').
move=> hP1 hP2.
exact: current_flat_lipschitz_pushforward_data_independent.
Qed.
End AdmissibleDeformationChainNestedDomain.

Section AdmissibleDeformationChainSmallerDomain.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation spt := (fun p (P : C p) =>
  @current_support R h2 n Full hFull p P).
Variables u w : X -> R.
Hypothesis hu : is_admissible_weight u.
Hypothesis hw : is_admissible_weight w.
Local Notation Wu := (admissible_domain u).
Local Notation Ww := (admissible_domain w).
Local Notation hWu := (@admissible_domain_interior R n u hu).
Local Notation hWw := (@admissible_domain_interior R n w hw).
Hypothesis hWU : forall x, Ww x -> Wu x.
Variables f g : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hgu : is_admissible_function u g.
Hypothesis hfw : is_admissible_function w f.
Hypothesis hgw : is_admissible_function w g.

(** Source for [admissible_chain_image_smaller_domain]: if {w > 0} is
    contained in {u > 0} and f, g are u and w admissible, then the
    chains h#([0,1] x P) computed from {u > 0} and from {w > 0} agree
    for flat P with spt P in {w > 0}, by the neighbourhood independence
    of the affine chain, Federer 4.1.14, pp. 371-372, used in 4.2.2,
    p. 398. *)
Lemma admissible_chain_image_smaller_domain p (P : C p)
    (hP : @is_flat_current R h2 n p Full hFull P) (hS : spt p P `<=` Ww) :
  @admissible_chain_image R h2 n k u hu f g hfu hgu p P =
    @admissible_chain_image R h2 n k w hw f g hfw hgw p P.
Proof.
have hSu : spt p P `<=` Wu by move=> x /hS; exact: hWU.
have hFu := admissible_restriction_flat hu hP hSu.
have hFw := admissible_restriction_flat hw hP hS.
rewrite (admissible_chain_image_value hfu hgu hFu).
rewrite (admissible_chain_image_value hfw hgw hFw).
pose Su := @current_open_restriction R h2 n p Wu Full hWu hFull
  (fun (x : X) (_ : Wu x) => I) P.
have hSpt : @current_support R h2 n Wu hWu p Su `<=` Ww.
  rewrite /Su current_open_restriction_support.
  by move=> x [_ hx]; exact: hS.
have hTrans := @current_open_restriction_transitive R h2 n p Ww Wu Full hWw
  hWu hFull hWU (fun (x : X) (_ : Wu x) => I) (fun (x : X) (_ : Ww x) => I) P.
have hRflat : @is_flat_current R h2 n p Ww hWw
    (@current_open_restriction R h2 n p Ww Wu hWw hWu hWU Su).
  by rewrite /Su hTrans.
rewrite (@admissible_chain_nested_domain R h2 n k p Wu Ww hWu hWw hWU f g
  (admissible_function_local hfu) (admissible_function_local hgu)
  (admissible_function_local hfw) (admissible_function_local hgw) Su hFu hSpt
  hRflat).
exact: (current_affine_chain_full_congruence _ _ hRflat hFw hTrans).
Qed.
End AdmissibleDeformationChainSmallerDomain.
