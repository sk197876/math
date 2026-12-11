(** Federer (1969), 2.10.11, p. 176,
    used in 4.1.30, p. 388:
    a source exceptional set of zero Hausdorff
    measure has null image under the original
    restricted Lipschitz map. Hence every point of
    almost every full original fibre avoids it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [hausdorff_lipschitz_source_almost_full_fibres]:
    transport the original source exceptional set to
    the target before asserting the every-point fibre
    formula in 4.1.30, p. 388.
    Only a Lipschitz bound on W is needed;
    the source need not be measurable or finite,
    and fibres need not be countable. *)
Theorem hausdorff_lipschitz_source_almost_full_fibres
    (R:realType) (X Y:metricType R) m (W:set X) (F:X->Y) (P:set X):
  is_metric_lipschitz W F->
  measure_almost_everywhere_on (@hausdorff_measure R X m) W P->
  measure_almost_everywhere (@hausdorff_measure R Y m)
    [set y|forall x,W x->F x=y->P x].
Proof.
move=>[L [_ hBound]] hSource.
pose H:=@hausdorff_measure R Y m.
pose hH:=@hausdorff_measure_is_measure R Y m.
pose Bad:=W `\` P.
have hBad: H (F @` Bad)=0.
  have hEstimate:=@hausdorff_lipschitz_on_bound R X Y W F L m Bad hBound
    (fun x hx=>hx.1).
  have hNull:@hausdorff_measure R X m Bad=0:=hSource.
  rewrite hNull mule0 in hEstimate.
  apply/eqP;by rewrite eq_le hEstimate (measure_nonnegative hH).
have hAway:measure_almost_everywhere H (~` (F @` Bad)).
  by rewrite /measure_almost_everywhere setCK.
apply:(measure_almost_everywhere_mono hH _ hAway)=>y hY x hWX hPoint.
apply:contrapT=>hNotP;apply:hY;exists x;last exact:hPoint.
by split.
Qed.
