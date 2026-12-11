(** Giusti (2003), section 3.4, Lemma 3.4, pp. 95–96.
    Assemble the reflected first derivatives, with their original
    signs, and compute the Lp factor for the full gradient length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric OrthogonalMaps FiniteCoordinates NormDifferentialUP
  MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import SobolevGradientLength WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionLp BoundaryReflectionLipschitzWeak
  BoundaryReflectionTheorem.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionGradient.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Local Notation B t := [set x : E | NX x < t].
Local Notation U t := [set x : E | NX x < t /\ 0 < x ord0].
Local Notation mu W := (measure_restrict Leb W).
Variables (r p : R).
Hypotheses (hr : 0 < r) (hp : 1 < p).
Local Notation hOpen := (@giusti_3_4_open_upper_interior R n r hr).
Local Notation hBall := (@giusti_10_3_round_patch_interior R n r).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Local Notation d i := (gt_one_coordinate_multiindex i).
Local Notation len F := (fun x : X => NX (F x)).
Local Notation Z w := (fun i => @giusti_3_4_reflected_partial R n i (w i)).
Local Notation W w := (fun x : X => ([ffun i => w i x] : X)).

Theorem giusti_3_4_reflection_gradient (u : X -> R) (w : 'I_m -> X -> R) :
  L (U r) u ->
  (forall i, L (U r) (w i) /\ has_weak_derivative hOpen (d i) u (w i)) ->
  let v := (fun x : X => u (fold x)) in
  L (B r) v /\
  (forall i, L (B r) (Z w i) /\ has_weak_derivative hBall (d i) v (Z w i)) /\
  N (B r) v = real_power 2 p^-1*N (U r) u /\
  L (B r) (len (W (Z w))) /\
  N (B r) (len (W (Z w))) = real_power 2 p^-1*N (U r) (len (W w)).
Proof.
move=> hu hw v.
have hEach i := @giusti_3_4_even_reflection_of_weak_partial R n r p hr hp i u (w i)
  hu (hw i).1 (hw i).2.
have [hV [_ [_ [hVN _]]]] := hEach ord0.
split=> //; split; first by move=> i; exact: (conj (hEach i).2.1 (hEach i).2.2.1).
split=> //.
have hNorm x : NX (Q x)=NX x.
  exact: (@orthogonal_map_norm R _ _ _ _ hX hX Q (@giusti_3_4_flat_reflection_orthogonal R n) x).
have hW : L (U r) (len (W w)).
  apply: (@gt_sobolev_gradient_length_lp R E m (mu (U r)) (measure_restrict_is_measure hm (U r)) p (ltW hp))=> i.
  have e : (fun x : X => W w x i)=w i by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (hw i).1.
have eU : [set x : E | 0 < @coordinate_head R n x] `&` B r=U r.
  by apply/seteqP; split=> x [hx hy]; split.
have eU' : B r `&` [set x : E | 0 < x ord0]=U r.
  by apply/seteqP; split=> x [hx hy]; split.
have [_ [_ [a [ha hA]]]] := @giusti_10_3_round_half_patch_measure R n r hr.
have hA' : mu (B r `&` [set x : E | 0 < x ord0]) setT=a%:E by rewrite eU' -eU.
have hWL : L (B r `&` [set x : E | 0 < x ord0]) (len (W w)) by rewrite eU'.
have hBM := @giusti_10_3_round_patch_measurable R n r.
have hInv x : B r (Q x) <-> B r x.
  change ((NX (Q x)<r) <-> (NX x<r)).
  by rewrite hNorm.
have h := @giusti_3_4_reflection_lp R n (B r) p a hBM hInv hp ha hA'
  (len (W w)) 1 hWL (@normr1 R).
have eV : (fun x : E => (if x ord0 < 0 then (1:R) else 1)*len (W w) (fold x)) = len (W (Z w)).
  apply: funext=> x.
  have eVec : W (Z w) x = (if x ord0 < 0 then Q (W w (fold x)) else W w (fold x)).
    apply/ffunP=> i.
    rewrite /giusti_3_4_reflected_partial ffunE.
    case: (x ord0 < 0); last by rewrite ffunE.
    rewrite giusti_3_4_flat_reflection_coordinate ffunE.
    by case: (i == ord0); rewrite ?mulN1r ?mul1r.
  change ((if x ord0 < 0 then (1:R) else 1)*NX (W w (fold x))=NX (W (Z w) x)).
  transitivity (NX (if x ord0 < 0 then Q (W w (fold x)) else W w (fold x))).
  - by case: (x ord0 < 0); rewrite ?hNorm mul1r.
  exact: esym (congr1 NX eVec).
by rewrite eU' eV in h.
Qed.
End BoundaryReflectionGradient.
