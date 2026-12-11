(** Federer (1969), 4.2.29, p. 435. Put the actual complex
    strata of the support hull on the common ball at the
    original centre, with the paired real geometry needed
    for the current comparison. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormClosureLaws NormDifferentialUP NormBoundedLinearTopology
  NormOpenDomainLaws
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitian
  StandardHermitianCoordinates HermitianRealImaginary
  ComplexEuclideanCoordinates
  HolomorphicSetLocalDepth HolomorphicFiniteStratificationUP
  FunctionalHolomorphicSubmanifoldUP FunctionalHolomorphicContainment
  FunctionalHolomorphicManifold HolomorphicSubmanifoldHigherDegreeNull
  HausdorffMeasure InnerOwnNormTopology MeasureBasic SetGermUP
  HolomorphicChainLocalStrata HolomorphicFunctionalTranslation
  HolomorphicPairedComponents HolomorphicPairedStratumGeometry
  HolomorphicVarietyCurrentMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicChainBlockPreparation.
Variable R : realType.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation XI := (inner_metric_space hB).
Local Notation CI := (inner_metric_space (hermitian_real_inner_product
  (@standard_hermitian_productP R n))).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation pre A := (unpair @^-1` A).
Local Notation p := (m+m)%N.
Local Notation ball r := ([set x : CX | NC x < r]).
Local Notation Func d U S := (@is_functional_holomorphic_submanifold R n d U S).
Local Notation HM k := (@hausdorff_measure R XI k).

(** Source for [norm_complex_ball_open]: openness of the actual complex ball,
  supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma norm_complex_ball_open r : @open CT (ball r).
Proof.
rewrite openE=> x hx.
apply: (@norm_domain_interior_neighbourhood R XR NC hNC (ball r) x).1.
exists (r-NC x); split; first by rewrite subr_gt0.
move=> h hh; change (is_true (NC (x+h) < r)).
apply: le_lt_trans (real_seminorm_triangle hNC.1 x h) _.
have hSum : NC h + NC x < (r-NC x) + NC x by rewrite ltrD2r.
by rewrite subrK addrC in hSum.
Qed.

(** Source for [holomorphic_chain_block_preparation]:
    the translated finite strata on the common neighbourhood
    in Federer 4.2.29, p. 435, with exact finite component
    families, frontier inclusions and Hausdorff bounds. *)
Theorem holomorphic_chain_block_preparation (D Z : set CX) a :
  @open CT D -> D a -> Z a -> (@holomorphic_set_local_depth R n Z a <= m)%N ->
  exists (V : set CX) (N : nat) (S : 'I_N -> set CX) (d : 'I_N -> nat)
    (G : 'I_N -> set X),
  @open CT V /\ V a /\ V `<=` D /\ (Z `&` V) `<=` \bigcup_i S i /\
  (forall i j x, S i x -> S j x -> i = j) /\
  forall i,
    (d i <= m)%N /\ Func (d i) V (S i) /\
    finite_set (@connected_component XT (pre (S i)) @` (pre (S i))) /\
    (HM p (pre (S i)) < +oo)%E /\
    (pre V `&` @closure XT (pre (S i))) `<=` pre (S i) `|` G i /\
    G i `<=` \bigcup_(j in [set j : 'I_N | (j<i)%N]) pre (S j) /\
    HM p.-1 (G i) = 0%E /\
    ((d i < m)%N -> HM p (pre (S i)) = 0%E).
Proof.
move=> hD haD haZ hDim.
have [alpha [e [N [V0 [S [G [rho [he [hRho [hStrat hBalls]]]]]]]]]] :=
  @holomorphic_chain_local_strata R n m D Z a hD haD haZ hDim.
pose r := (0 + rho) / 2.
have [hr hrho] := midf_lt hRho.
have [hClosed [hSupport [hMass [hNull hBall]]]] := hBalls r hr hrho.
pose V : set CX := [set x | ball r (-a+x)].
pose S' (i : 'I_N) : set CX := [set x | (ball r `&` S i) (-a+x)].
pose G' (i : 'I_N) : set X := [set x | (ball r `&` G i) (-a+unpair x)].
have hV : @open CT V := @open_comp CT CT (fun x => -a + x) (ball r)
  (fun x _ => @real_norm_metric_translate_continuous R XR NC hNC (-a) x)
  (@norm_complex_ball_open r).
have haV : V a.
  change (NC (-a+a) < r).
  by rewrite addNr (real_seminorm_zero hNC.1).
have hVD : V `<=` D.
  move=> x hx.
  have hx' : ball r (-a+x) := hx.
  have h := @hClosed (-a+x) (ltW hx').
  move: h; change (D (a+(-a+x)) -> D x).
  by rewrite addrA addrN add0r.
have hSupport' : Z `&` V `<=` \bigcup_i S' i.
  move=> x [hxZ hxV].
  have hShift : Z (a+(-a+x)) by rewrite addrA addrN add0r.
  have [i _ hi] := @hSupport (-a+x) (conj hShift hxV).
  by exists i; split.
have hDisj i j x : S' i x -> S' j x -> i = j.
  move=> hi hj; apply/val_inj; apply/eqP; rewrite eqn_leq; apply/andP; split.
  - rewrite leqNgt; apply/negP=> hji.
    apply: (@holomorphic_stratification_disjoint _ _ _ _ _ _ _ _ _ _ _ hBall
      i (-a+x) hi).
    right; by exists j.
  rewrite leqNgt; apply/negP=> hij.
  apply: (@holomorphic_stratification_disjoint _ _ _ _ _ _ _ _ _ _ _ hBall
    j (-a+x) hj).
  right; by exists i.
have [d hD'] := choice (holomorphic_stratification_functional hBall).
exists V, N, S', d, G'.
split=> //; split=> //; split=> //; split=> //; split=> // i.
have [hdi hFunc] := hD' i.
split; first exact: leq_trans hdi he.
split; first exact: (@functional_holomorphic_source_translation R n (d i)
  (ball r) (ball r `&` S i) (-a) hFunc).
split.
- exact: (@holomorphic_paired_translated_finite_components R n (ball r `&` S
  i) a
    (holomorphic_stratification_components hBall i)).
split.
- rewrite (@holomorphic_paired_translate_hausdorff R n a p (ball r `&` S i)).
  apply: le_lt_trans _ hMass.
  apply: (@measure_mono R CI _ (@hausdorff_measure_is_measure R CI p)).
  move=> x [hxR hxS]; split; last exact hxR.
  by exists i.
split.
- move=> x [hxV hxCl].
  have hxCl' := @holomorphic_paired_translate_closure R n a (ball r `&` S i)
  x hxCl.
  exact: (@holomorphic_stratification_boundary _ _ _ _ _ _ _ _ _ _ _
    hBall i (-a+unpair x) (conj hxV hxCl')).
split.
- move=> x hxG.
  have [hx0 | [j hj hxJ]] := @holomorphic_stratification_boundary_earlier
    _ _ _ _ _ _ _ _ _ _ _ hBall i (-a+unpair x) hxG.
  - exact: False_ind _ hx0.
  by exists j.
split.
- by rewrite (@holomorphic_paired_translate_hausdorff R n a p.-1
    (ball r `&` G i)) setIC; exact: hNull i.
move=> hdlt.
have hdStep : (d i + d i < m + d i)%N by rewrite ltn_add2r.
have hdl : (d i + d i < p)%N := leq_trans hdStep (leq_add (leqnn m) (ltnW
  hdlt)).
have hSmall := @holomorphic_submanifold_higher_degree_null R n (d i) p
  (ball r `&` S i) hdl (functional_holomorphic_submanifold_holomorphic hFunc).
by rewrite (@holomorphic_paired_translate_hausdorff R n a p (ball r `&` S i)).
Qed.
End HolomorphicChainBlockPreparation.
