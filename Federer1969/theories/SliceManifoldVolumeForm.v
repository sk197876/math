(** Federer (1969), 4.3.13, p. 451: a form of degree n on an
    open neighbourhood of the target manifold, normalised against
    its given orienting n-vectorfield. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerProductUP
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  HilbertFormCompactness ExteriorGrading AlternatingForms AlternatingPairing
  InnerExterior ExteriorNorm ExteriorCovectorInner Comass ComassEuclidean
  Mass MassEuclidean CurrentCoefficientNorms EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldNeighbourhoodRetraction RetractionUP
  NormCoordinateTopology MetricSubsetBackground MetricSubsetCorestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldVolumeForm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable D : nat.
Local Notation X := (R_n R D).
Local Notation hX := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation XT := (real_norm_metric_space hX).
Local Notation ip := (@euclidean_inner_product R D).
Local Notation hip := (@euclidean_inner_productP R D).
Local Notation e := (@coordinate_basis R D).
Local Notation he := (@coordinate_basisP R D).
Local Notation V n := (exterior_power X n).
Local Notation A n := (A_m X R^o n).
Local Notation M n := (@current_vector_mass R h2 D n).
Local Notation F n := (@current_form_comass R h2 D n).
Local Notation hM n := (@current_vector_mass_real_norm R h2 D n).
Local Notation hF n := (@current_form_comass_real_norm R h2 D n).
Local Notation VT n := (real_norm_metric_space (hM n)).
Local Notation AT n := (real_norm_metric_space (hF n)).
Local Notation pol n := (@inner_exterior_form R h2 X ip hip n).
Local Notation N n := (@exterior_norm R h2 X ip hip n).

(** Source for [slice_manifold_volume_comass]: the comparison of the
    comass and Euclidean norms in Federer 1.8.1, p. 38, and the
    isometry of the exterior polarity in 1.7.5, p. 33. *)
Local Lemma slice_manifold_volume_comass n (v : V n) : F n (pol n v) <= N n v.
Proof.
case: n v=> [|n] v.
  by rewrite /current_form_comass inner_exterior_form_norm.
rewrite /current_form_comass -(@inner_exterior_form_norm R h2 X ip hip D e he n.+1 v).
exact: (@comass_le_euclidean R h2 X ip hip D e he n.+1 _ _
  (@comassP R h2 X ip hip D e he n.+1 (ltn0Sn n) (pol n.+1 v))).
Qed.

(** Source for [slice_manifold_polarity_continuous]: continuity of the
    polarity in the mass and comass norms of Federer 4.1.7, p. 357,
    by the two Euclidean norm comparisons in 1.8.1, p. 38. *)
Local Lemma slice_manifold_polarity_continuous n :
  continuous (fun v : VT n => (pol n v : AT n)).
Proof.
have hMass (v : V n) : N n v <= M n v.
  case: n v=> [|n] v; first exact: lexx.
  exact: (@euclidean_le_mass R h2 X ip hip D e he n.+1 (ltn0Sn n)
    (@comass R h2 X ip hip D e he n.+1 (ltn0Sn n))
    (@comassP R h2 X ip hip D e he n.+1 (ltn0Sn n)) v _
    (@massP R h2 X ip hip D e he n.+1 (ltn0Sn n) v)).
move=> a U hU.
have [r hr hBall] := (metricType_numDomainType.nbhs_mdistP (pol n a : AT n) U).1 hU.
apply: (metricType_numDomainType.nbhs_mdistP a _).2.
exists r=> // b hb; apply: hBall.
change (F n (pol n a - pol n b) < r).
rewrite -linearB.
apply: (le_lt_trans (slice_manifold_volume_comass (a - b))).
apply: (le_lt_trans (hMass (a - b))).
exact hb.
Qed.

Variable n : nat.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable P : BT -> VT n.
Hypothesis hB : @is_euclidean_submanifold R D n 1 B.
Hypothesis hP : @is_submanifold_orienting_field R h2 D n B P.

(** Source for [slice_manifold_volume_field_on_target]: the polarity
    of the unit orienting field (Federer 1.7.5, pp. 32–33, and 4.1.31,
    p. 389) normalises the coefficient form of 4.3.13, p. 451. *)
Lemma slice_manifold_volume_field_on_target :
  exists F0 : BT -> AT n,
    [ /\ continuous F0, (forall b, pairing (P b) (F0 b) = 1) & forall b, F n (F0 b) <= 1 ].
Proof.
pose F0 := fun b : BT => (pol n (P b) : AT n).
have hPContinuous : continuous P := @submanifold_orienting_continuous R h2 D n B P hP.
exists F0; split.
- move=> b; exact: (continuous_comp (hPContinuous b) (@slice_manifold_polarity_continuous n (P b))).
- move=> b; change (@exterior_inner_form R h2 X ip hip n (P b) (P b) = 1).
  by rewrite -exterior_norm_square (submanifold_orienting_unit hP b) expr1n.
- move=> b; apply: (le_trans (slice_manifold_volume_comass _)).
  by rewrite (submanifold_orienting_unit hP b).
Qed.

(** Source for [slice_manifold_normalised_volume_form]: the continuous
    form Omega of Federer 4.3.13, p. 451. Extend the exterior polarity
    of the unit orienting field (4.1.31, p. 389, and 1.7.5, pp. 32–33)
    along the neighbourhood retraction of 3.1.20, pp. 232–233. The
    form is set to zero outside the neighbourhood. *)
Theorem slice_manifold_normalised_volume_form :
  exists (W : set XT) (Omega : XT -> AT n),
    [/\ open W, B `<=` W,
      continuous (fun x : set_type W => Omega (set_val x)),
      (forall b : BT, pairing (P b) (Omega (set_val b)) = 1) &
      forall x, F n (Omega x) <= 1 ].
Proof.
have [W [r [hW hR]]] := @submanifold_neighbourhood_retraction R D n 1 B hB.
pose hMr := @norm_class_retraction_continuous R X _ hX W B r 1 hR.
pose rB := @metric_subset_corestriction R [the metricType R of XT]
  (@metric_subset R [the metricType R of XT] W) B (fun x => r (set_val x))
  (fun x => @metric_retraction_range _ _ _ _ _ hMr _ (set_valP x)).
have hrB : continuous rB := @metric_retraction_continuous R [the metricType R of XT] W B r hMr.
pose Omega (x : XT) : AT n :=
  match pselect (W x) with
  | left hx => pol n (P (rB (exist _ x (mem_set hx))))
  | right _ => 0
  end.
have hOmega (x : set_type W) : Omega (set_val x) = pol n (P (rB x)).
  rewrite /Omega; case: pselect=> hx.
  - have hEq : exist (fun y : XT => y \in W) (set_val x) (mem_set hx) = x.
      case: x hx=> y hy hx.
      congr (exist _ y _); exact: bool_irrelevance.
    by rewrite hEq.
  - by exfalso; exact: hx (set_valP x).
exists W, Omega; split.
- exact: hW.
- exact: norm_retraction_subset hR.
- have hIdentity : (fun x : set_type W => Omega (set_val x)) =
      (fun x : set_type W => (pol n (P (rB x)) : AT n)) := funext hOmega.
  rewrite hIdentity=> x.
  have hPContinuous : continuous P := @submanifold_orienting_continuous R h2 D n B P hP.
  have hPPol : continuous (fun b : BT => (pol n (P b) : AT n)).
    move=> b; exact: (continuous_comp (hPContinuous b) (@slice_manifold_polarity_continuous n (P b))).
  exact: (continuous_comp (hrB x) (hPPol (rB x))).
- move=> b.
  pose w : set_type W := exist _ (set_val b) (mem_set (norm_retraction_subset hR (set_valP b))).
  have hrw : rB w = b.
    apply: val_inj; change (r (set_val b) = set_val b).
    exact: (@norm_retraction_fixed R X (inner_norm hip) hX W B r 1 hR (set_val b) (set_valP b)).
  change (pairing (P b) (Omega (set_val w)) = 1).
  rewrite hOmega hrw.
  change (@exterior_inner_form R h2 X ip hip n (P b) (P b) = 1).
  by rewrite -exterior_norm_square (submanifold_orienting_unit hP b) expr1n.
- move=> x; rewrite /Omega; case: pselect=> hx.
  - apply: (le_trans (slice_manifold_volume_comass _)).
    by rewrite (submanifold_orienting_unit hP).
  - by rewrite (real_seminorm_zero (hF n).1) ler01.
Qed.
End SliceManifoldVolumeForm.
