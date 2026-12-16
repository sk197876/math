(** MK2, Lemma 3.9. The class-two hypothesis relative to a compact
    interval supplies a common open neighbourhood for the curve
    and its two actual derivative fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLocal NormClassOneUP NormClassZeroTopology
  NormBoundedLinearTopology RelativeClassUP NormHigherCurveDerivativeUP PartialFunctionUP.
From MK2 Require Import DerivativeOnSubsets IntervalDerivative.
From MK2 Require Import CompactCurveDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactCurveExtension.
Variables (R : realType) (Y : lmodType R) (NY : Y -> R).
Hypothesis hNY : is_real_norm NY.
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).
Local Notation ext := (@is_norm_relative_extension R X Y NX NY hNX hNY).
Local Notation rel := (@norm_class_relative R X Y NX NY hNX hNY).
Local Notation d := (@mk2_derivative_on_subset R Y NY hNY).

(** The single-extension form of relative class on a compact
    interval. Pasting the two endpoint extensions into an open
    interval uses the local agreement proof of Federer 3.1.20. *)
Lemma mk2_compact_interval_class_extension (a b : R) (f : X -> Y) k :
  a < b -> rel `[a,b] `[a,b] f k -> exists U g, ext `[a,b] `[a,b] f k U g.
Proof.
move=> hab hRelative; pose I : set X := `[a,b].
have ha : I a by change (a <= a <= b); rewrite lexx ltW.
have hb : I b by change (a <= b <= b); rewrite lexx andbT ltW.
have [Ua [ga [hUa [hga hA]]]] := hRelative a ha.
have [Ub [gb [hUb [hgb hB]]]] := hRelative b hb.
pose J : set X := fun x => (a < x < b)%R.
pose Ja : set X := Ua `&` [set x | x < b].
pose Jb : set X := Ub `&` [set x | a < x].
pose U : set X := J `|` (Ja `|` Jb).
pose g (x : X) := if x < a then ga x else if b < x then gb x else f x.
have hEq x : I x -> g x=f x.
  change ((a <= x <= b) -> g x=f x).
  move=> /andP [hxA hxB]; by rewrite /g (le_gtF hxA) (le_gtF hxB).
have hInJ x : J x -> I x.
  change ((a < x < b) -> (a <= x <= b)).
  by move=> /andP [hxA hxB]; rewrite (ltW hxA) (ltW hxB).
have hJU : I `<=` U.
  move=> x hx; have /andP [hax hxb] : a <= x <= b := hx.
  case: (eqVneq x a)=> [->|hxa]; first by right; left; split.
  case: (eqVneq x b)=> [->|hxb']; first by right; right; split.
  left; apply/andP; split.
  - by rewrite lt_neqAle eq_sym hxa hax.
  - by rewrite lt_neqAle hxb' hxb.
have hJa x : Ja x -> ga x=g x.
  move=> [hx hxB]; rewrite /g (le_gtF (ltW hxB)).
  case: (ltP x a)=> hxa; first reflexivity.
  by symmetry; apply: (hA x _ hx).2; change (a <= x <= b); rewrite hxa ltW.
have hJb x : Jb x -> gb x=g x.
  move=> [hx hxA]; rewrite /g (le_gtF (ltW hxA)).
  case: (ltP b x)=> hxb; first reflexivity.
  by symmetry; apply: (hB x _ hx).2; change (a <= x <= b); rewrite hxb andbT ltW.
have hOpenA x : Ja x -> norm_domain_interior NX Ja x.
  move=> [hxU hxB].
  have [r [hr hBall]] := (norm_class_continuous hga hxU).1.
  exists (Num.min r (b-x)); split.
    by rewrite lt_min hr subr_gt0.
  move=> u; rewrite lt_min=> /andP [hu hv]; split; first exact: hBall u hu.
  change (is_true (`|u| < b-x)) in hv; change (x+u < b).
  have hLe := ler_norm u; lra.
have hOpenB x : Jb x -> norm_domain_interior NX Jb x.
  move=> [hxU hxA].
  have [r [hr hBall]] := (norm_class_continuous hgb hxU).1.
  exists (Num.min r (x-a)); split.
    by rewrite lt_min hr subr_gt0.
  move=> u; rewrite lt_min=> /andP [hu hv]; split; first exact: hBall u hu.
  change (is_true (`|u| < x-a)) in hv; change (a < x+u).
  have hLe : -u <= `|u| by have hLe := ler_norm (-u); by rewrite normrN in hLe.
  lra.
exists U,g; split; last by split=> // x hx; split=> //; rewrite hEq.
apply: norm_class_local_representatives=> x [hx|[hx|hx]].
- have [V [f0 [hxV [hf0 hf]]]] := hRelative x (hInJ x hx).
  exists (J `&` V), f0; split; first by split.
  split; first by move=> z [hz _]; left.
  split.
  + have hCont := norm_class_continuous hf0.
    apply: norm_class_open_restriction hf0; first by move=> z [_ hz].
    move=> z [hzJ hzV].
    have /andP [haz hzb] := hzJ.
    have [r [hr hBall]] := (hCont z hzV).1.
    have hPos : 0 < Num.min (z-a) (b-z) by rewrite lt_min !subr_gt0 haz hzb.
    exists (Num.min r (Num.min (z-a) (b-z))); split; first by rewrite lt_min hr hPos.
    move=> u; rewrite !lt_min=> /andP [hu /andP [huA huB]]; split; last exact: hBall u hu.
    change (is_true (`|u| < z-a)) in huA; change (is_true (`|u| < b-z)) in huB.
    have hNeg : -u <= `|u| by have hv := ler_norm (-u); by rewrite normrN in hv.
    have hPosU := ler_norm u.
    change (a < z+u < b); apply/andP; split; lra.
  + move=> z [hzJ hzV]; have hz := hInJ z hzJ.
    by rewrite hEq // -(hf z hz hzV).2.
- exists Ja,ga; split=> //; split; first by move=> z hz; right; left.
  split; last exact hJa.
  apply: norm_class_open_restriction hga; first by move=> z [].
  exact hOpenA.
- exists Jb,gb; split=> //; split; first by move=> z hz; right; right.
  split; last exact hJb.
  apply: norm_class_open_restriction hgb; first by move=> z [].
  exact hOpenB.
Qed.

(** The derivative fields obtained from the ambient extension agree
    with both iterates of the actual partial derivative on the
    interval. The ambient representatives permit integration. *)
Lemma mk2_compact_relative_class_two_fields (a b : R) (f : X -> Y) :
  a < b -> rel `[a,b] `[a,b] f 2%N ->
  exists (U : set X) (g v w : X -> Y),
    (`[a,b] : set X) `<=` U /\ @open RX U /\
    (forall x, (`[a,b] : set X) x -> g x=f x /\
      partial_function_graph (d `[a,b] f) x (v x) /\
      partial_function_graph (d `[a,b] v) x (w x)) /\
    (forall x, U x -> has_norm_differential NX NY U g x (scalar_coefficient_linear_map (v x)) /\
      has_norm_differential NX NY U v x (scalar_coefficient_linear_map (w x))) /\
    norm_class hNX hNY U v 1%N /\ norm_class_zero NX NY U w.
Proof.
move=> hab hRelative.
have [U [g [hg [hIU hEq]]]] := mk2_compact_interval_class_extension hab hRelative.
have [v [hv hDg]] := mk2_open_curve_class_derivative hg.
have [w [hw hDv]] := mk2_open_curve_class_derivative hv.
have hOpen : @open RX U := @norm_class_zero_domain_open R X Y NX NY hNX U g
  (norm_class_continuous hg).
exists U,g,v,w; split=> //; split=> //; split.
- move=> x hx; split; first exact: esym (hEq x hx).2.
  split.
  + have hActual := @mk2_compact_curve_derivative_from_extension R Y NY hNY a b x f g U
      (scalar_coefficient_linear_map (v x)) hab hx hOpen
      (fun z hz _ => esym (hEq z hz).2) (hDg x (hIU x hx)).
    by change (partial_function_graph (d `[a,b] f) x (1*:v x)) in hActual; rewrite scale1r in hActual.
  + have hActual := @mk2_compact_curve_derivative_from_extension R Y NY hNY a b x v v U
      (scalar_coefficient_linear_map (w x)) hab hx hOpen
      (fun z _ _ => erefl (v z)) (hDv x (hIU x hx)).
    by change (partial_function_graph (d `[a,b] v) x (1*:w x)) in hActual; rewrite scale1r in hActual.
- split; first by move=> x hx; split; [exact: hDg|exact: hDv].
  by split; first exact hv; exact: norm_class_continuous hw.
Qed.
End CompactCurveExtension.
