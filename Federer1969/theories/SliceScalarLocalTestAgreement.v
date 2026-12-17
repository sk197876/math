(** Federer (1969), 4.3.1, pp. 435 and 437. For a fixed test, the
    defining scalar ball means only use the map on an open
    neighbourhood of the support of that test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP SmoothTestSpaces CurrentSpaces
  CurrentSupportGeometry CurrentContraction CurrentTestContractionSupport
  CurrentOpenRestriction CurrentApproximationOpenRestriction
  CurrentFlatSupportNeighbourhoodRestriction CurrentFlatLipschitzSourceNeighbourhood
  CurrentLipschitzPushforwardExtensional CurrentFlatLipschitzPushforwardSealed
  MapSliceLocalFlat MapSliceLimitExtension SliceScalarLocalLimits FlatCurrentsUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceScalarLocalTestAgreement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation U := (@setT X).
Local Notation V := (@setT Y).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hV := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation DT d := (@current_test_space R h2 N U hU d).
Local Notation spt d := (@current_support R h2 N U hU d).
Local Notation tspt d := (@current_test_support R h2 N d U hU).
Local Notation cv d := (@current_value R h2 N U hU d).
Local Notation inc d := (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU d)).
Local Notation m := (k+1)%N.
Local Notation L d := (@is_locally_flat_current R h2 N d U hU).
Local Notation Loc W g := (@is_locally_metric_lipschitz R XT YT W g).
Local Notation im := (fun (_ : X) (_ : True) => Logic.I).
Local Notation At g hg T hT y Z := (@is_map_slice_local_at R h2 N 1 k U hU g hg T hT y Z).

(** Federer (1969), 4.3.1, p. 435, uses [f#(T⌞psi)] for the
    fixed test [psi]. Locality of the compact flat image from
    4.1.14, pp. 370–371, gives identical ball actions for two maps
    agreeing on a neighbourhood of its support. *)
Lemma slice_scalar_local_test_map_agreement (f g : X -> Y)
    (hf : Loc U f) (hg : Loc U g) (T : C m) (hT : L m T)
    (psi : DT k) (W : set XT) (hW : forall x, W x -> norm_domain_interior NX W x)
    (y : Y) (Z Z' : C k) :
  tspt k psi `<=` W -> (forall x, W x -> f x = g x) ->
  At f hf T hT y Z -> At g hg T hT y Z' -> cv k Z psi = cv k Z' psi.
Proof.
move=> hSupp hAgree hZ hZ'.
pose P := @current_contraction R h2 N k 1 U hU (inc k psi) T.
pose hP := @slice_scalar_test_contraction_flat R h2 N k U hU T hT psi.
have hOff : spt 1 P `<=` W := subset_trans
  (@current_contraction_test_support_subset R h2 N k 1 U hU psi T) hSupp.
pose hWU (x : X) (_ : W x) := (Logic.I : True).
have [hS _] := @flat_current_support_neighbourhood_restriction R h2 N 1 U W hU hW
  hWU P hP hOff.
have hF := @current_flat_lipschitz_pushforward_open_restriction R h2 N 1 1 U W V hU hW hV
  hWU f im hf P hP hOff hS.
have hG := @current_flat_lipschitz_pushforward_open_restriction R h2 N 1 1 U W V hU hW hV
  hWU g im hg P hP hOff hS.
pose hfW := @metric_local_lipschitz_domain_restriction R XT YT U W f hWU hf.
pose hgW := @metric_local_lipschitz_domain_restriction R XT YT U W g hWU hg.
have hEq := @current_flat_lipschitz_pushforward_domain_agreement R h2 N 1 1 W V hW hV
  f g (fun x hx => im x (hWU x hx)) (fun x hx => im x (hWU x hx)) hfW hgW hAgree _ hS.
have hVal := etrans hF (etrans hEq (esym hG)).
have hL := (@slice_scalar_local_at_limits R h2 N k U hU f hf T hT y Z).1 hZ psi.
have hL' := (@slice_scalar_local_at_limits R h2 N k U hU g hg T hT y Z').1 hZ' psi.
rewrite /slice_scalar_local_test_quotient -/P -/hP hVal in hL.
exact: (map_slice_radial_limit_unique hL hL').
Qed.
End SliceScalarLocalTestAgreement.
