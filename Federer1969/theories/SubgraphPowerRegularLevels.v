(** Federer (1969), 4.5.15, p. 510, and 4.5.9(31),
    pp. 504–505. As the power substitution is class one, it
    preserves nullity of the exceptional set of levels,
    by 3.2.33, p. 270. Away from the zero level the derivative
    multiplier is nonzero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassOneUP NormClassOneLinear NormDifferentialUP
  EuclideanOneCoordinate ScalarEuclideanApproximateLimits
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic ClassOneDomainNullImage
  RealPower SignedRealPower SubgraphAbsolutePowerEuclidean.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_euclidean_power_regular_levels]: the
    conull regular levels of the power substituted in Federer
    4.5.15, p. 510. *)
Theorem subgraph_euclidean_power_regular_levels (R : realType) (t : R) n
    (f : R_n R n -> R_n R 1) (D : R_n R n -> Hom (R_n R n) (R_n R 1)) :
  1 < t ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set z |
    forall x, f x = euclidean_one_embed z -> forall y, exists v, D x v=y] ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) [set z |
    forall x, subgraph_euclidean_absolute_power t (f x) = euclidean_one_embed z ->
    forall y, exists v, (t * signed_real_power (t-1) (euclidean_one_project (f x)) *: D x) v=y].
Proof.
move=> ht hReg.
pose E := R_n R 1.
pose N := inner_norm (@euclidean_inner_productP R 1).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R 1).
pose L := @lebesgue_scalar_measure R.
pose hL := @lebesgue_scalar_is_measure R.
pose e := @euclidean_one_embed R.
pose s := @euclidean_one_project R.
pose W := @subgraph_euclidean_absolute_power R t.
pose A := (~` [set z | forall x, f x = e z -> forall y, exists v, D x v=y]).
pose B := e @` A.
have hBA : e @^-1` B = A.
  apply/seteqP; split=> z.
  - move=> [a ha hEq].
    have hE : injective e := can_inj (@euclidean_one_embedK R).
    have -> : z = a := esym (hE _ _ hEq).
    exact ha.
  - by move=> hz; exists z.
have hBN : @euclidean_lebesgue_measure R 1 B = 0%E.
  by rewrite euclidean_one_embed_measure_preimage hBA.
pose J := hom_of_linear (@linear_id R E).
have hJ : norm_bounded_linear N N J.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite /J hom_of_linearE mul1r.
have hId := @norm_class_one_linear_field R E E N N hN hN setT J
  (fun x _ => @norm_full_domain_interior R E N x) hJ.
have hW := @subgraph_euclidean_absolute_power_class R t ht 1 J _ hId.
have hClass : norm_class_one N N setT W.
  exact: (ex_intro _ _ hW).
have hWN := @class_one_domain_null_image R 1 1 setT B W hClass (subsetT B) hBN.
rewrite (euclidean_hausdorff_spherical_lebesgue (W @` B)).1 euclidean_one_embed_measure_preimage in hWN.
have hNull := @measure_null_union R R L hL (e @^-1` (W @` B)) [set 0] hWN
  (@lebesgue_scalar_singleton R 0).
apply: (@measure_null_subset R R L hL _ _ _ hNull)=> z hBad.
case: (pselect (z=0))=> hz; first by right.
left; apply: contrapT=> hNo; apply: hBad=> x hF y.
have hx : s (f x) != 0.
  apply/eqP=> he; have hZ := congr1 s hF.
  have hT0 : t != 0 by rewrite (gt_eqF (lt_trans ltr01 ht)).
  change (s (e (real_power `|s (f x)| t)) = s (e z)) in hZ.
  change (@euclidean_one_project R (f x) = 0) in he.
  rewrite /s /e !euclidean_one_embedK he normr0 (real_power_zero_base hT0) in hZ.
  exact: hz (esym hZ).
have hGood : forall y', exists v, D x v=y'.
  apply: contrapT=> hNoD; apply: hNo.
  exists (f x); last exact: hF.
  exists (s (f x)); last exact: euclidean_one_projectK.
  move=> hA; apply: hNoD.
  have eK : e (s (f x)) = f x := @euclidean_one_projectK R (f x).
  exact: (@hA x (esym eK)).
pose c := t * signed_real_power (t-1) (s (f x)).
have hc : c != 0.
  have hp0 : 0 < real_power `|s (f x)| (t-1).
    by apply: real_power_strictly_positive; rewrite normr_gt0.
  by rewrite /c /signed_real_power !mulf_eq0
    (gt_eqF (lt_trans ltr01 ht)) (gt_eqF hp0) sgr_eq0 (negbTE hx).
have [v hv] := hGood (c^-1 *: y).
exists v; by rewrite hom_scaleE hv scalerA mulfV ?scale1r.
Qed.
