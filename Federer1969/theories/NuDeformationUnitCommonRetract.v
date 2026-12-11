(** Federer (1969), 4.2.26, pp. 425–426 and 431.
    An enlarged compact Lipschitz neighbourhood retract
    carries the ordinary approximants and both possible
    lifts of their classes. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry FlatCurrentFinite
  IntegralCurrentClassesUP IntegralCurrentInclusions
  LipschitzNeighbourhoodRetractUP
  CompactLipschitzRetractEnlargement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitCommonRetract.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variable p : nat.
Local Notation C := (@current_space R h2 n Full hFull p).
Local Notation spt := (@current_support R h2 n Full hFull p).
Variable T : C.
Variables J1 J2 : Index.

(** Source for [nu_deformation_unit_common_retract]:
    include the two lift compacts together with the
    support of T in the interior of a compact
    Lipschitz neighbourhood retract, as used in
    Federer 4.2.26, pp. 425–426 and 431. *)
Lemma nu_deformation_unit_common_retract :
  @is_integral_flat_current R h2 n Full hFull p T ->
  exists J : Index,
    @is_metric_lipschitz_neighbourhood_retract R XT Full (car J) /\
    (forall x, spt T x -> Int (car J) x) /\
    car J1 `<=` car J /\ car J2 `<=` car J.
Proof.
move=> [K hK].
pose H := smooth_compact_union K (smooth_compact_union J1 J2).
have [J [hIn hRetr]] := @compact_lipschitz_retract_enlargement R n Full hFull H.
have hFrom x : car H x -> car J x.
  move=> hx; exact (@norm_domain_interior_member R X NX hNX (car J) x (hIn x
  hx)).
exists J; split=> //; split.
  move=> x hx; apply: hIn; left.
  exact: (@flat_current_supported_support R h2 n p Full hFull K T
    (integral_flat_current_is_flat_supported hK) x hx).
split.
  by move=> x hx; apply: hFrom; right; left.
by move=> x hx; apply: hFrom; right; right.
Qed.
End NuDeformationUnitCommonRetract.
