import { Wordmark } from "@microsimulator/ui";
import { Link } from "react-router";

import { repository } from "./repository.ts";

const link = "text-muted transition-colors duration-150 hover:text-ink";

export function Footer() {
  return (
    <footer className="border-t border-line">
      <div className="mx-auto flex max-w-[76rem] flex-col gap-6 px-5 py-10 text-[14px] sm:flex-row sm:items-center sm:px-8">
        <div className="mr-auto">
          <Wordmark size={18} />
          <p className="mt-2 text-quiet">
            Open source under the MIT License. Made by DRAGGON Lab.
          </p>
        </div>
        <nav aria-label="Footer" className="flex flex-wrap gap-x-6 gap-y-2">
          <Link to="/docs" className={link}>
            Docs
          </Link>
          <Link to="/download" className={link}>
            Download
          </Link>
          <a href={repository} className={link}>
            Source
          </a>
          <a href={`${repository}/issues`} className={link}>
            Report a problem
          </a>
        </nav>
      </div>
    </footer>
  );
}
